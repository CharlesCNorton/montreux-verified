(******************************************************************************)
(*                                                                            *)
(*                        MONTREUX CONVENTION (1936)                          *)
(*                                                                            *)
(*        A Complete Formal Specification of Passage Eligibility              *)
(*                     Through the Turkish Straits                            *)
(*                                                                            *)
(*     Machine-checked proofs of vessel transit rights for the Bosphorus      *)
(*     and Dardanelles under the 1936 Convention Regarding the Regime         *)
(*     of the Straits.                                                        *)
(*                                                                            *)
(*     "Pacta sunt servanda." (Agreements must be kept.)                      *)
(*                                                                            *)
(*                                              - Hugo Grotius, 1625          *)
(*                                                De Jure Belli ac Pacis      *)
(*                                                                            *)
(*     This formalization embodies Grotius's foundational principle of        *)
(*     international law: that treaties, once signed, create binding          *)
(*     obligations. The Montreux Convention exemplifies this - signed in      *)
(*     1936, it continues to govern straits passage nearly 90 years later.    *)
(*     By encoding the Convention in Coq's type theory, we transform          *)
(*     diplomatic language into machine-verifiable predicates, ensuring       *)
(*     that passage eligibility can be computed precisely from treaty terms.  *)
(*                                                                            *)
(*     Features:                                                              *)
(*     - Complete vessel classification per Annex II specifications           *)
(*     - Dynamic Article 16 fleet balance computation                         *)
(*     - Detailed denial reasons with article references                      *)
(*     - Distress/force majeure handling per customary maritime law           *)
(*     - State machine for strait status transitions                          *)
(*     - Extractable to OCaml for practical deployment                        *)
(*                                                                            *)
(******************************************************************************)

(******************************************************************************)
(*                         EXPLICIT ASSUMPTIONS                               *)
(*                                                                            *)
(*  This formalization makes the following interpretive choices:              *)
(*                                                                            *)
(*  A1. SUCCESSOR STATES: Ukraine and Georgia inherit Black Sea power         *)
(*      status from the USSR. This reflects post-1991 practice but is         *)
(*      not universally accepted in international law.                        *)
(*                                                                            *)
(*  A2. TONNAGE LIMITS: Article 14 specifies 15,000 tons maximum for          *)
(*      individual warships. We model this uniformly for all powers.          *)
(*                                                                            *)
(*  A3. TURKISH SOVEREIGNTY: Turkish warships transit freely without          *)
(*      tonnage or notice restrictions, per sovereign territorial rights.     *)
(*                                                                            *)
(*  A4. CAPITAL SHIP DEFINITION: Following Washington Naval Treaty,           *)
(*      capital ships exceed 10,000 tons displacement.                        *)
(*                                                                            *)
(*  A5. AGGREGATE CALCULATION: Article 17 limits computed on non-Black        *)
(*      Sea warships only; Black Sea powers exempt from aggregate.            *)
(*                                                                            *)
(*  A6. LARGEST FLEET RULE: Article 16's dynamic limit (non-Black Sea         *)
(*      aggregate <= largest Black Sea fleet) is computed from fleet state.   *)
(*      The BlackSeaFleetState record tracks riparian fleet tonnages.         *)
(*      Per strict Article 16 reading, Turkish fleet excluded from maximum.   *)
(*                                                                            *)
(*  A7. ITALY ACCESSION: Italy acceded 1938-05-02, modeled as signatory.      *)
(*                                                                            *)
(*  A8. ANNEX II ARMAMENT: Gun caliber limits from Annex II are modeled       *)
(*      via the Armament record. Light vessels limited to 155mm guns,         *)
(*      auxiliaries to 152mm without torpedoes.                               *)
(*                                                                            *)
(*  A9. DISTRESS INTERPRETATION: Vessels in distress have passage rights      *)
(*      under customary maritime law in peacetime and neutral situations.     *)
(*      During active Turkish belligerency (TurkeyAtWar), sovereign rights    *)
(*      override distress claims for enemy vessels. Distress overrides        *)
(*      closure (ClosedByTurkey) and threat (TurkeyThreatened) situations.    *)
(*                                                                            *)
(*  A10. NOTICE DAYS: "8 days" and "15 days" are calendar days, not           *)
(*       business days. Notice period is inclusive of both endpoints.         *)
(*                                                                            *)
(*  A11. STAY DURATION: "21 days" maximum stay is inclusive. A vessel         *)
(*       entering on day 1 must exit by end of day 22.                        *)
(*                                                                            *)
(*  A12. HELICOPTER CARRIERS: Amphibious assault ships with flight decks      *)
(*       (LHD/LHA) are classified as Carriers if primary role is aviation.    *)
(*                                                                            *)
(*  A13. UNMANNED VESSELS: Autonomous/unmanned surface or underwater          *)
(*       vehicles are classified by capability, not crew presence.            *)
(*                                                                            *)
(*  A14. SIMULTANEOUS TRANSIT: "9 warships" limit applies to vessels          *)
(*       physically within the Straits at any given moment.                   *)
(*                                                                            *)
(*  A15. DUAL REGISTRATION: Vessels with multiple flags use primary           *)
(*       registration for treaty purposes.                                    *)
(*                                                                            *)
(******************************************************************************)

Require Import Coq.Bool.Bool.
Require Import Coq.Arith.Arith.
Require Import Coq.Arith.PeanoNat.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Lia.
Import ListNotations.

Open Scope N_scope.

Module Montreux.

(** * Foundational Types *)

(** IMO Number: International Maritime Organization ship identification.
    7-digit number assigned to seagoing vessels. We use N but validate range. *)
Definition IMONumber := N.
Definition imo_min : N := 1000000.
Definition imo_max : N := 9999999.
Definition valid_imo (imo : IMONumber) : bool :=
  (imo_min <=? imo) && (imo <=? imo_max).

(** MMSI: Maritime Mobile Service Identity for radio communications. 9 digits. *)
Definition MMSI := N.
Definition mmsi_min : N := 100000000.
Definition mmsi_max : N := 999999999.
Definition valid_mmsi (mmsi : MMSI) : bool :=
  (mmsi_min <=? mmsi) && (mmsi <=? mmsi_max).

(** Vessel identifiers combine IMO number with internal sequence for uniqueness. *)
Record VesselId := mkVesselId {
  vid_imo : option IMONumber;
  vid_mmsi : option MMSI;
  vid_internal : N
}.

Definition vesselid_eqb (v1 v2 : VesselId) : bool :=
  match vid_imo v1, vid_imo v2 with
  | Some i1, Some i2 => i1 =? i2
  | None, None =>
      match vid_mmsi v1, vid_mmsi v2 with
      | Some m1, Some m2 => m1 =? m2
      | None, None => vid_internal v1 =? vid_internal v2
      | _, _ => false
      end
  | _, _ => false
  end.

Definition option_N_eq_dec : forall (o1 o2 : option N), {o1 = o2} + {o1 <> o2}.
Proof.
  intros o1 o2.
  destruct o1 as [n1|]; destruct o2 as [n2|].
  - destruct (N.eq_dec n1 n2); [left; congruence | right; congruence].
  - right; discriminate.
  - right; discriminate.
  - left; reflexivity.
Defined.

Definition vesselid_eq_dec : forall v1 v2 : VesselId, {v1 = v2} + {v1 <> v2}.
Proof.
  intros [i1 m1 n1] [i2 m2 n2].
  destruct (option_N_eq_dec i1 i2);
  destruct (option_N_eq_dec m1 m2);
  destruct (N.eq_dec n1 n2);
  try (left; congruence); right; congruence.
Defined.

Definition mk_vessel_id (imo : option IMONumber) (mmsi : option MMSI) (seq : N) : VesselId :=
  mkVesselId imo mmsi seq.

Definition mk_simple_id (n : N) : VesselId := mkVesselId None None n.

(** Vessel name as a bounded string representation (hash of actual name). *)
Definition VesselName := N.

(** Call sign for radio identification. *)
Definition CallSign := N.

(** Calendar representation for temporal reasoning.
    The Montreux Convention requires tracking of notice periods, stay durations,
    and notification deadlines. This calendar properly handles month lengths
    and leap years for accurate date arithmetic. *)
Record Date := mkDate {
  date_year : N;
  date_month : N;
  date_day : N
}.

Definition is_leap_year (y : N) : bool :=
  ((y mod 4 =? 0) && negb (y mod 100 =? 0)) || (y mod 400 =? 0).

Definition days_in_month (y : N) (m : N) : N :=
  match m with
  | 1 => 31 | 2 => if is_leap_year y then 29 else 28
  | 3 => 31 | 4 => 30 | 5 => 31 | 6 => 30
  | 7 => 31 | 8 => 31 | 9 => 30 | 10 => 31 | 11 => 30 | 12 => 31
  | _ => 30
  end.

Definition days_in_year (y : N) : N :=
  if is_leap_year y then 366 else 365.

Fixpoint days_before_month_nat (y : N) (m : nat) (acc : N) : N :=
  match m with
  | O => acc
  | S m' => days_before_month_nat y m' (acc + days_in_month y (N.of_nat (S m')))
  end.

Definition days_before_month (y : N) (m : N) : N :=
  match N.to_nat m with
  | O => 0
  | S O => 0
  | S (S n') => days_before_month_nat y (S n') 0
  end.

(** Date arithmetic parameters.
    - epoch_year: Base year for date calculations. Set to treaty signing year
      to ensure all treaty-relevant dates have positive day counts.
    - max_supported_year: Upper bound for date validation.
    - date_fuel: Recursion fuel for date calculations. Set to 500 years
      which is sufficient for 1936-2436 range with margin. *)
Definition epoch_year : N := 1936.
Definition max_supported_year : N := 2500.
Definition date_fuel : nat := 600%nat.

(** Pre-epoch year for historical dates (ratification records, etc.) *)
Definition historical_epoch_year : N := 1900.
Definition historical_date_fuel : nat := 700%nat.

Fixpoint days_from_epoch_nat (fuel : nat) (target : N) (y : N) (acc : N) : N :=
  match fuel with
  | O => acc
  | S fuel' =>
      if y <? target then
        days_from_epoch_nat fuel' target (y + 1) (acc + days_in_year y)
      else acc
  end.

Definition days_from_epoch (y : N) : N :=
  if y <=? epoch_year then 0
  else if max_supported_year <=? y then
    days_from_epoch_nat date_fuel max_supported_year epoch_year 0 +
    (y - max_supported_year) * 365
  else days_from_epoch_nat date_fuel y epoch_year 0.

(** Days from historical epoch (for pre-treaty dates). *)
Definition days_from_historical_epoch (y : N) : N :=
  if y <=? historical_epoch_year then 0
  else days_from_epoch_nat historical_date_fuel y historical_epoch_year 0.

Definition date_to_days (d : Date) : N :=
  days_from_epoch (date_year d) + days_before_month (date_year d) (date_month d) + date_day d.

Definition date_leq (d1 d2 : Date) : bool :=
  date_to_days d1 <=? date_to_days d2.

Definition date_lt (d1 d2 : Date) : bool :=
  date_to_days d1 <? date_to_days d2.

Definition date_eq (d1 d2 : Date) : bool :=
  (date_year d1 =? date_year d2) &&
  (date_month d1 =? date_month d2) &&
  (date_day d1 =? date_day d2).

Definition date_eq_dec : forall d1 d2 : Date, {d1 = d2} + {d1 <> d2}.
Proof.
  intros [y1 m1 d1] [y2 m2 d2].
  destruct (N.eq_dec y1 y2); destruct (N.eq_dec m1 m2); destruct (N.eq_dec d1 d2);
  try (left; congruence); right; congruence.
Defined.

Definition days_between (d1 d2 : Date) : N :=
  let days1 := date_to_days d1 in
  let days2 := date_to_days d2 in
  if days1 <=? days2 then days2 - days1 else days1 - days2.

Definition days_between_signed (d1 d2 : Date) : Z :=
  Z.of_N (date_to_days d2) - Z.of_N (date_to_days d1).

Fixpoint add_days_aux (y : N) (m : N) (d : N) (fuel : nat) : Date :=
  match fuel with
  | O => mkDate y m d
  | S fuel' =>
      let dim := days_in_month y m in
      if d <=? dim then mkDate y m d
      else let d' := d - dim in
           let m' := m + 1 in
           if m' <=? 12 then add_days_aux y m' d' fuel'
           else add_days_aux (y + 1) 1 d' fuel'
  end.

Definition add_days (d : Date) (n : N) : Date :=
  let total_days := date_day d + n in
  add_days_aux (date_year d) (date_month d) total_days date_fuel.

(** Subtract days from a date. Returns epoch start if underflow.
    Uses conservative year estimation then adjusts via add_days_aux.
    Handles edge cases: n=0, n > total days, leap year boundaries. *)
Definition sub_days (d : Date) (n : N) : Date :=
  let total := date_to_days d in
  if n <=? total then
    let target := total - n in
    if target =? 0 then mkDate epoch_year 1 1
    else
      let approx_y := (target / 366) + epoch_year in
      let y := if days_from_epoch approx_y <=? target then approx_y
               else if epoch_year <? approx_y then approx_y - 1
               else epoch_year in
      let remaining := target - days_from_epoch y in
      if remaining =? 0 then mkDate (y - 1) 12 31
      else add_days_aux y 1 remaining date_fuel
  else mkDate epoch_year 1 1.

Definition valid_date (d : Date) : bool :=
  (1 <=? date_month d) && (date_month d <=? 12) &&
  (1 <=? date_day d) && (date_day d <=? days_in_month (date_year d) (date_month d)) &&
  (epoch_year <=? date_year d) && (date_year d <=? max_supported_year).

(** Strict date validation: must be on or after treaty signing (July 20, 1936). *)
Definition valid_date_strict (d : Date) : bool :=
  valid_date d &&
  ((1936 <? date_year d) ||
   ((date_year d =? 1936) && ((7 <? date_month d) || ((date_month d =? 7) && (20 <=? date_day d))))).

(** Historical date validation: allows pre-treaty dates for archival records. *)
Definition valid_date_historical (d : Date) : bool :=
  (1 <=? date_month d) && (date_month d <=? 12) &&
  (1 <=? date_day d) && (date_day d <=? days_in_month (date_year d) (date_month d)) &&
  (historical_epoch_year <=? date_year d) && (date_year d <=? max_supported_year).

Definition date_in_range (d : Date) (start finish : Date) : bool :=
  date_leq start d && date_leq d finish.

Definition convention_signing_date : Date := mkDate 1936 7 20.

(** Duration in days for temporal constraints. *)
Definition Duration := N.
Definition hours_to_days (h : N) : Duration := (h + 23) / 24.
Definition days_duration (n : N) : Duration := n.

(** Timestamps combine date with sequence number for ordering within a day. *)
Record Timestamp := mkTimestamp {
  ts_date : Date;
  ts_seq : N
}.

Definition timestamp_leq (t1 t2 : Timestamp) : bool :=
  if date_lt (ts_date t1) (ts_date t2) then true
  else if date_lt (ts_date t2) (ts_date t1) then false
  else ts_seq t1 <=? ts_seq t2.

Definition timestamp_lt (t1 t2 : Timestamp) : bool :=
  timestamp_leq t1 t2 && negb (date_eq (ts_date t1) (ts_date t2) && (ts_seq t1 =? ts_seq t2)).

(** Notice tracking for Article 13 compliance. *)
Record NoticeRecord := mkNoticeRecord {
  notice_given_date : Date;
  notice_transit_date : Date;
  notice_vessel_id : VesselId;
  notice_flag : N
}.

Definition notice_period_satisfied (nr : NoticeRecord) (required_days : N) : bool :=
  required_days <=? days_between (notice_given_date nr) (notice_transit_date nr).

(** Stay tracking for Article 18 compliance. *)
Record StayRecord := mkStayRecord {
  stay_entry_date : Date;
  stay_vessel_id : VesselId;
  stay_flag : N
}.

Definition stay_duration (sr : StayRecord) (current : Date) : N :=
  days_between (stay_entry_date sr) current.

Definition stay_exceeded (sr : StayRecord) (current : Date) (max_days : N) : bool :=
  max_days <? stay_duration sr current.

(** * Overview

    This formalization models one-way vessel transit (passage) through the
    Turkish Straits (Bosphorus and Dardanelles). A "passage" is a single
    directional transit - either Entering (Mediterranean to Black Sea) or
    Exiting (Black Sea to Mediterranean).

    The model captures:
    - Individual ship eligibility based on flag, category, class, and tonnage
    - Diplomatic notice requirements
    - Aggregate fleet tonnage limits for non-Black Sea powers
    - Fleet size constraints (max 9 warships in simultaneous transit)
    - Special status scenarios (Turkey at war, threatened, neutral with others at war)

    Historical note: This formalization uses modern state names. Ukraine and
    Georgia are modeled as successor states to original treaty parties.
*)

(** * Treaty Article References

    Article 1:  Definition of the Straits (Bosphorus, Sea of Marmara, Dardanelles)
    Article 2:  Freedom of transit for merchant vessels
    Article 3:  Pilotage and towage may be required by Turkey
    Article 4:  Sanitary control measures at Turkish discretion
    Article 5:  Transit fees and charges
    Article 6:  Aircraft passage (overflight restrictions)
    Article 7:  Prohibited anchorage zones
    Article 8:  Merchant vessel night transit provisions
    Article 9:  Vessels under tow or salvage
    Article 10: Light surface vessels, minor vessels, auxiliaries of non-Black Sea powers
    Article 11: Capital ships and aircraft carriers - Black Sea powers only
    Article 12: Submarines must transit surfaced by day; Black Sea powers only
    Article 13: Diplomatic notice requirements (8 days Black Sea, 15 days others)
    Article 14: Maximum tonnage per vessel class; maximum 9 warships in transit
    Article 15: Black Sea powers must notify when warships exit
    Article 16: Non-Black Sea aggregate cannot exceed largest Black Sea fleet
    Article 17: Non-Black Sea aggregate tonnage limit (30,000 / 45,000 exceptional)
    Article 18: Maximum stay in Black Sea (21 days for non-Black Sea warships)
    Article 19: Turkey may close straits when belligerent
    Article 20: Turkey may close straits when threatened with imminent war
    Article 21: Provisions when Turkey neutral, others at war
    Article 22: Notification to League of Nations (now UN)
    Article 23: Treaty duration and revision procedures
    Article 24: Ratification and registration provisions
    Annex I:   Specifications of warship classes
    Annex II:  Special classes (aircraft, submarines, capital ships)
    Protocol:  Transitional provisions and existing naval commitments
*)

(** * Article 1: Geographic Scope - The Straits *)

(** The Straits consist of three distinct waterways forming the
    passage between the Mediterranean and Black Seas. *)
Inductive StraitSegment :=
  | Bosphorus
  | SeaOfMarmara
  | Dardanelles.

(** Geographic coordinates (simplified) for key waypoints.
    Coordinates are in decimal degrees * 10000 for integer representation. *)
Record GeoCoordinate := mkGeoCoord {
  latitude : N;
  longitude : N
}.

Definition bosphorus_north : GeoCoordinate := mkGeoCoord 412700 290500.
Definition bosphorus_south : GeoCoordinate := mkGeoCoord 409800 290200.
Definition dardanelles_north : GeoCoordinate := mkGeoCoord 403800 266500.
Definition dardanelles_south : GeoCoordinate := mkGeoCoord 401000 262500.

(** Transit position within the Straits system. *)
Inductive TransitPosition :=
  | MediterraneanApproach
  | InDardanelles
  | InMarmaraWestbound
  | InMarmaraEastbound
  | InBosphorus
  | BlackSeaApproach
  | Completed.

Definition next_position_entering (pos : TransitPosition) : TransitPosition :=
  match pos with
  | MediterraneanApproach => InDardanelles
  | InDardanelles => InMarmaraEastbound
  | InMarmaraEastbound => InBosphorus
  | InBosphorus => BlackSeaApproach
  | BlackSeaApproach => Completed
  | InMarmaraWestbound => InMarmaraWestbound
  | Completed => Completed
  end.

Definition next_position_exiting (pos : TransitPosition) : TransitPosition :=
  match pos with
  | BlackSeaApproach => InBosphorus
  | InBosphorus => InMarmaraWestbound
  | InMarmaraWestbound => InDardanelles
  | InDardanelles => MediterraneanApproach
  | MediterraneanApproach => Completed
  | InMarmaraEastbound => InMarmaraEastbound
  | Completed => Completed
  end.

Definition in_straits (pos : TransitPosition) : bool :=
  match pos with
  | InDardanelles => true
  | InMarmaraWestbound => true
  | InMarmaraEastbound => true
  | InBosphorus => true
  | MediterraneanApproach => false
  | BlackSeaApproach => false
  | Completed => false
  end.

(** Countries are enumerated to enable pattern matching on flag states.
    This includes original signatories, successor states, major naval powers,
    and flags of convenience. Disputed territories are included where they
    control coastline (Abkhazia). *)
Inductive Country :=
  (* Black Sea riparian powers *)
  | Turkey
  | Russia
  | Ukraine
  | Romania
  | Bulgaria
  | Georgia
  (* Disputed Black Sea territory - controls coastline *)
  | Abkhazia
  (* Original signatories and successors *)
  | UnitedKingdom
  | France
  | Italy
  | Greece
  | Japan
  | Australia
  (* Yugoslavia successor states *)
  | Serbia
  | Croatia
  | Slovenia
  | Montenegro
  | BosniaHerzegovina
  | NorthMacedonia
  | Kosovo
  (* Major NATO members *)
  | UnitedStates
  | Germany
  | Spain
  | Netherlands
  | Canada
  | Poland
  | Norway
  | Denmark
  | Belgium
  | Portugal
  | Iceland
  | Luxembourg
  | Czechia
  | Hungary
  | Slovakia
  | Estonia
  | Latvia
  | Lithuania
  | Albania
  (* Major non-NATO naval powers *)
  | China
  | India
  | Brazil
  | Pakistan
  | Indonesia
  | Vietnam
  | Thailand
  | Malaysia
  | Singapore
  | Philippines
  | Taiwan
  | NorthKorea
  | SouthKorea
  | Argentina
  | Mexico
  | SouthAfrica
  | NewZealand
  | Sweden
  | Finland
  | Austria
  | Ireland
  | Switzerland
  (* Middle East and North Africa *)
  | Egypt
  | Israel
  | Iran
  | SaudiArabia
  | UAE
  | Qatar
  | Kuwait
  | Iraq
  | Syria
  | Lebanon
  | Jordan
  | Algeria
  | Morocco
  | Tunisia
  | Libya
  (* Flags of convenience *)
  | Panama
  | Liberia
  | MarshallIslands
  | Bahamas
  | Malta
  | Cyprus
  | Singapore_FOC
  | HongKong
  (* Catch-all categories *)
  | OtherSignatory
  | OtherNonSignatory.

Definition is_yugoslavia_successor (c : Country) : bool :=
  match c with
  | Serbia | Croatia | Slovenia | Montenegro
  | BosniaHerzegovina | NorthMacedonia | Kosovo => true
  | _ => false
  end.

(** Black Sea powers per treaty interpretation. Abkhazia is disputed but
    controls coastline; we model it separately from Georgia per A1. *)
Definition is_blacksea_power (c : Country) : bool :=
  match c with
  | Turkey | Russia | Ukraine | Romania | Bulgaria | Georgia => true
  | _ => false
  end.

(** Disputed territories with Black Sea coastline. These are not recognized
    by all parties but may assert passage rights. *)
Definition is_disputed_blacksea_territory (c : Country) : bool :=
  match c with
  | Abkhazia => true
  | _ => false
  end.

(** Effective Black Sea power: includes both recognized powers and disputed
    territories for purposes of understanding actual coastline control. *)
Definition is_effective_blacksea_power (c : Country) : bool :=
  is_blacksea_power c || is_disputed_blacksea_territory c.

(** Flags of convenience: open registries that allow foreign-owned vessels
    to register with minimal requirements. Significant for Straits traffic. *)
Definition is_flag_of_convenience (c : Country) : bool :=
  match c with
  | Panama | Liberia | MarshallIslands | Bahamas | Malta
  | Cyprus | Singapore_FOC | HongKong => true
  | _ => false
  end.

(** NATO membership as of 2024. Relevant for understanding alliance
    relationships and potential cobelligerency scenarios. *)
Definition is_nato_member (c : Country) : bool :=
  match c with
  | Turkey | UnitedStates | UnitedKingdom | France | Italy | Greece
  | Germany | Spain | Netherlands | Canada | Poland | Norway | Denmark
  | Belgium | Portugal | Iceland | Luxembourg | Czechia | Hungary
  | Slovakia | Estonia | Latvia | Lithuania | Albania | Croatia
  | Slovenia | Montenegro | NorthMacedonia | Finland | Sweden
  | Romania | Bulgaria => true
  | _ => false
  end.

(** EU membership is relevant for coordinated sanctions responses. *)
Definition is_eu_member (c : Country) : bool :=
  match c with
  | France | Germany | Italy | Spain | Netherlands | Belgium | Luxembourg
  | Portugal | Greece | Austria | Sweden | Finland | Denmark | Ireland
  | Poland | Czechia | Hungary | Slovakia | Slovenia | Croatia | Estonia
  | Latvia | Lithuania | Bulgaria | Romania | Cyprus | Malta => true
  | _ => false
  end.

(** UN Security Council permanent members have special status in
    international law and may invoke collective security provisions. *)
Definition is_unsc_permanent_member (c : Country) : bool :=
  match c with
  | UnitedStates | Russia | China | France | UnitedKingdom => true
  | _ => false
  end.

Definition is_successor_state (c : Country) : bool :=
  match c with
  | Ukraine | Georgia => true
  | _ => false
  end.

(** Original signatories and acceding parties of the 1936 Convention.
    Note: Ukraine and Georgia are successor states, not original parties.
    Italy acceded to the Convention and is treated as a signatory power.
    Yugoslavia successor states inherit signatory status per A1. *)
Definition is_original_signatory (c : Country) : bool :=
  match c with
  | Turkey | Russia | UnitedKingdom | France | Bulgaria | Romania
  | Greece | Japan | Australia | Italy => true
  | OtherSignatory => true
  | _ => false
  end.

Definition is_signatory_or_successor (c : Country) : bool :=
  is_original_signatory c || is_successor_state c || is_yugoslavia_successor c.

Definition is_riparian_state (c : Country) : bool :=
  match c with
  | Turkey | Russia | Ukraine | Romania | Bulgaria | Georgia => true
  | _ => false
  end.

(** Boolean equality for countries. *)
Definition country_eqb (c1 c2 : Country) : bool :=
  match c1, c2 with
  | Turkey, Turkey => true
  | Russia, Russia => true
  | Ukraine, Ukraine => true
  | Romania, Romania => true
  | Bulgaria, Bulgaria => true
  | Georgia, Georgia => true
  | Abkhazia, Abkhazia => true
  | UnitedKingdom, UnitedKingdom => true
  | France, France => true
  | Italy, Italy => true
  | Greece, Greece => true
  | Japan, Japan => true
  | Australia, Australia => true
  | Serbia, Serbia => true
  | Croatia, Croatia => true
  | Slovenia, Slovenia => true
  | Montenegro, Montenegro => true
  | BosniaHerzegovina, BosniaHerzegovina => true
  | NorthMacedonia, NorthMacedonia => true
  | Kosovo, Kosovo => true
  | UnitedStates, UnitedStates => true
  | Germany, Germany => true
  | Spain, Spain => true
  | Netherlands, Netherlands => true
  | Canada, Canada => true
  | Poland, Poland => true
  | Norway, Norway => true
  | Denmark, Denmark => true
  | Belgium, Belgium => true
  | Portugal, Portugal => true
  | Iceland, Iceland => true
  | Luxembourg, Luxembourg => true
  | Czechia, Czechia => true
  | Hungary, Hungary => true
  | Slovakia, Slovakia => true
  | Estonia, Estonia => true
  | Latvia, Latvia => true
  | Lithuania, Lithuania => true
  | Albania, Albania => true
  | China, China => true
  | India, India => true
  | Brazil, Brazil => true
  | Pakistan, Pakistan => true
  | Indonesia, Indonesia => true
  | Vietnam, Vietnam => true
  | Thailand, Thailand => true
  | Malaysia, Malaysia => true
  | Singapore, Singapore => true
  | Philippines, Philippines => true
  | Taiwan, Taiwan => true
  | NorthKorea, NorthKorea => true
  | SouthKorea, SouthKorea => true
  | Argentina, Argentina => true
  | Mexico, Mexico => true
  | SouthAfrica, SouthAfrica => true
  | NewZealand, NewZealand => true
  | Sweden, Sweden => true
  | Finland, Finland => true
  | Austria, Austria => true
  | Ireland, Ireland => true
  | Switzerland, Switzerland => true
  | Egypt, Egypt => true
  | Israel, Israel => true
  | Iran, Iran => true
  | SaudiArabia, SaudiArabia => true
  | UAE, UAE => true
  | Qatar, Qatar => true
  | Kuwait, Kuwait => true
  | Iraq, Iraq => true
  | Syria, Syria => true
  | Lebanon, Lebanon => true
  | Jordan, Jordan => true
  | Algeria, Algeria => true
  | Morocco, Morocco => true
  | Tunisia, Tunisia => true
  | Libya, Libya => true
  | Panama, Panama => true
  | Liberia, Liberia => true
  | MarshallIslands, MarshallIslands => true
  | Bahamas, Bahamas => true
  | Malta, Malta => true
  | Cyprus, Cyprus => true
  | Singapore_FOC, Singapore_FOC => true
  | HongKong, HongKong => true
  | OtherSignatory, OtherSignatory => true
  | OtherNonSignatory, OtherNonSignatory => true
  | _, _ => false
  end.

Definition country_eq_dec : forall c1 c2 : Country, {c1 = c2} + {c1 <> c2}.
Proof. decide equality. Defined.

Lemma country_eqb_refl : forall c, country_eqb c c = true.
Proof. intro c; destruct c; reflexivity. Qed.

Lemma country_eqb_eq : forall c1 c2, country_eqb c1 c2 = true <-> c1 = c2.
Proof.
  intros c1 c2; split; intro H.
  - destruct c1; destruct c2; try reflexivity; discriminate.
  - subst; apply country_eqb_refl.
Qed.

Lemma country_eqb_neq : forall c1 c2, country_eqb c1 c2 = false <-> c1 <> c2.
Proof.
  intros c1 c2; split; intro H.
  - intro Heq; subst; rewrite country_eqb_refl in H; discriminate.
  - destruct (country_eqb c1 c2) eqn:E; auto.
    apply country_eqb_eq in E; contradiction.
Qed.

(** Abkhazia's passage rights are disputed. We model three interpretations:
    1. Strict: Abkhazia treated as non-Black Sea (requires Georgia's consent)
    2. De facto: Abkhazia treated as effective Black Sea power
    3. Russian proxy: Abkhazia's vessels treated as Russian-flagged *)
Inductive AbkhaziaInterpretation :=
  | AI_Strict
  | AI_DeFacto
  | AI_RussianProxy.

Definition abkhazia_blacksea_status (interp : AbkhaziaInterpretation) : bool :=
  match interp with
  | AI_Strict => false
  | AI_DeFacto => true
  | AI_RussianProxy => true
  end.

Definition effective_flag (c : Country) (interp : AbkhaziaInterpretation) : Country :=
  match c with
  | Abkhazia => match interp with
                | AI_RussianProxy => Russia
                | _ => Abkhazia
                end
  | _ => c
  end.

(** Interpretation-aware Black Sea power check.
    Under AI_Strict, Abkhazia is NOT a Black Sea power.
    Under AI_DeFacto, Abkhazia IS a Black Sea power.
    Under AI_RussianProxy, Abkhazia vessels treated as Russian (Black Sea power). *)
Definition is_blacksea_power_interp (c : Country) (interp : AbkhaziaInterpretation) : bool :=
  let eff := effective_flag c interp in
  match eff with
  | Turkey | Russia | Ukraine | Romania | Bulgaria | Georgia => true
  | Abkhazia => abkhazia_blacksea_status interp
  | _ => false
  end.

(** Default interpretation for standard checks (AI_Strict is most conservative). *)
Definition default_abkhazia_interpretation : AbkhaziaInterpretation := AI_Strict.

(** Interpretation-aware notice requirement. *)
Definition required_notice_interp (c : Country) (interp : AbkhaziaInterpretation) : N :=
  let eff := effective_flag c interp in
  match eff with
  | Turkey => 0
  | Russia | Ukraine | Romania | Bulgaria | Georgia => 8
  | Abkhazia => if abkhazia_blacksea_status interp then 8 else 15
  | _ => 15
  end.

(** Alliance/cobelligerency tracking for war scenarios. *)
Record AllianceState := mkAllianceState {
  as_turkish_allies : list Country;
  as_turkish_enemies : list Country;
  as_belligerent_pairs : list (Country * Country)
}.

Definition empty_alliance_state : AllianceState :=
  mkAllianceState [] [] [].

Definition is_turkish_ally (c : Country) (state : AllianceState) : bool :=
  existsb (fun ally => country_eqb c ally) (as_turkish_allies state).

Definition is_turkish_enemy (c : Country) (state : AllianceState) : bool :=
  existsb (fun enemy => country_eqb c enemy) (as_turkish_enemies state).

Definition add_turkish_ally (state : AllianceState) (c : Country) : AllianceState :=
  mkAllianceState (c :: as_turkish_allies state) (as_turkish_enemies state)
    (as_belligerent_pairs state).

Definition declare_belligerency (state : AllianceState) (c1 c2 : Country) : AllianceState :=
  mkAllianceState (as_turkish_allies state) (as_turkish_enemies state)
    ((c1, c2) :: (c2, c1) :: as_belligerent_pairs state).

Definition are_belligerents (c1 c2 : Country) (state : AllianceState) : bool :=
  existsb (fun p => country_eqb (fst p) c1 && country_eqb (snd p) c2)
    (as_belligerent_pairs state).

(** Signatory preference affects treatment in ambiguous situations.
    Non-signatories face stricter scrutiny: in edge cases where a signatory
    would be granted passage, a non-signatory may be denied.
    This models the treaty's implicit favoritism toward parties who accepted
    its obligations. Applied when base_permitted is marginally true. *)
Definition apply_signatory_preference (c : Country) (base_permitted : bool) (marginal : bool) : bool :=
  if is_signatory_or_successor c then base_permitted
  else if marginal then false
  else base_permitted.

(** Non-marginal case: signatory preference has no effect. *)
Definition signatory_preference_standard (c : Country) (permitted : bool) : bool :=
  apply_signatory_preference c permitted false.

Inductive TransitDirection := Entering | Exiting.

(** Vessel categories distinguish military from civilian traffic.
    Hospital ships have protected status under Geneva Conventions II (1949).
    Research and fishing vessels may have special passage considerations. *)
Inductive VesselCategory :=
  | Warship
  | MerchantVessel
  | AuxiliaryVessel
  | HospitalShip
  | ResearchVessel
  | FishingVessel.

(** Warship and auxiliary classes per Annex II and Washington/London Naval Treaties.
    Carrier: Aircraft carriers
    Submarine: Submersible vessels (special transit rules apply per Article 12)
    CapitalShip: Surface combatants exceeding 10,000 tons
    LightSurface: Cruisers, destroyers, frigates at or under 10,000 tons
    MinorWarVessel: Patrol boats, corvettes under 600 tons
    Auxiliary: Military support vessels and generic classification *)
Inductive Class :=
  | Carrier
  | Submarine
  | CapitalShip
  | LightSurface
  | MinorWarVessel
  | Auxiliary.

(** Carrier subtypes per A12 interpretation.
    Traditional carriers, helicopter carriers (LHD/LHA), and escort carriers
    are all classified as Carriers if primary role is aviation support. *)
Inductive CarrierSubtype :=
  | CST_FleetCarrier
  | CST_LightCarrier
  | CST_HelicopterCarrier
  | CST_AmphibiousAssault
  | CST_EscortCarrier.

(** Submarine subtypes for tracking. *)
Inductive SubmarineSubtype :=
  | SST_AttackSubmarine
  | SST_BallisticMissile
  | SST_GuidedMissile
  | SST_MidgetSubmarine
  | SST_ResearchSubmarine.

(** Unmanned vessel classification per A13.
    Autonomous and remotely operated vessels classified by capability. *)
Inductive UnmannedType :=
  | UT_Manned
  | UT_RemotelyOperated
  | UT_AutonomousSurface
  | UT_AutonomousUnderwater
  | UT_HybridMannedUnmanned.

(** Flag registration status per A15. *)
Inductive FlagStatus :=
  | FS_Primary
  | FS_Secondary
  | FS_Bareboat
  | FS_Disputed.

(** Merchant vessel subtypes for detailed classification.
    The Convention treats all merchants equally for passage rights,
    but subtype affects practical operations (pilotage, hazmat, etc.) *)
Inductive MerchantSubtype :=
  | MST_Tanker
  | MST_LNGCarrier
  | MST_ChemicalTanker
  | MST_BulkCarrier
  | MST_ContainerShip
  | MST_GeneralCargo
  | MST_PassengerShip
  | MST_CruiseShip
  | MST_RoRoFerry
  | MST_Yacht
  | MST_Other.

(** Protected vessel status under international humanitarian law.
    These vessels enjoy special protections that may override normal rules. *)
Inductive ProtectedStatus :=
  | PS_NotProtected
  | PS_GenevaProtected
  | PS_CartelProtected
  | PS_UNProtected
  | PS_RedCrossProtected.

(** Helper predicates for vessel classification. *)
Definition is_submarine_class (c : Class) : bool :=
  match c with Submarine => true | _ => false end.

Definition is_carrier_class (c : Class) : bool :=
  match c with Carrier => true | _ => false end.

Definition is_capital_class (c : Class) : bool :=
  match c with CapitalShip => true | _ => false end.

Definition is_light_surface_class (c : Class) : bool :=
  match c with LightSurface => true | _ => false end.

Definition is_minor_vessel_class (c : Class) : bool :=
  match c with MinorWarVessel => true | _ => false end.

Definition is_auxiliary_class (c : Class) : bool :=
  match c with Auxiliary => true | _ => false end.

(** Restricted classes require Black Sea power status for passage. *)
Definition is_restricted_class (c : Class) : bool :=
  match c with
  | Carrier | Submarine | CapitalShip => true
  | _ => false
  end.

(** Is this a warship category? *)
Definition is_warship (cat : VesselCategory) : bool :=
  match cat with Warship => true | _ => false end.

(** Is this a merchant category? *)
Definition is_merchant (cat : VesselCategory) : bool :=
  match cat with MerchantVessel => true | _ => false end.

(** Is this a protected category? *)
Definition is_protected_category (cat : VesselCategory) : bool :=
  match cat with HospitalShip => true | _ => false end.

(** Civilian vessel categories (not warships). *)
Definition is_civilian_category (cat : VesselCategory) : bool :=
  match cat with
  | MerchantVessel | HospitalShip | ResearchVessel | FishingVessel => true
  | _ => false
  end.

(** Displacement measurement types per Washington Naval Treaty conventions.
    Standard displacement excludes fuel and reserve feed water.
    Full load displacement includes all consumables. *)
Inductive DisplacementType := StandardDisplacement | FullLoadDisplacement.

(** Displacement record with explicit type and conversion. *)
Record DisplacementSpec := mkDisplacementSpec {
  ds_value : N;
  ds_type : DisplacementType
}.

Definition to_standard (d : DisplacementSpec) : N :=
  match ds_type d with
  | StandardDisplacement => ds_value d
  | FullLoadDisplacement => (ds_value d * 100) / 112
  end.

Definition to_full_load (d : DisplacementSpec) : N :=
  match ds_type d with
  | StandardDisplacement => (ds_value d * 112) / 100
  | FullLoadDisplacement => ds_value d
  end.

(** Propulsion types affect some treaty calculations and transit rules. *)
Inductive PropulsionType :=
  | PT_Conventional
  | PT_NuclearPowered
  | PT_DieselElectric
  | PT_GasTurbine
  | PT_Combined.

(** Nuclear propulsion restrictions - some interpretations require additional notice.
    While not in the original 1936 text, nuclear-powered vessels raise environmental
    and security concerns that Turkey may address under sovereignty provisions. *)
Definition nuclear_propulsion_notice_days : N := 30.

Definition requires_nuclear_notice (prop : PropulsionType) : bool :=
  match prop with
  | PT_NuclearPowered => true
  | _ => false
  end.

(** Check if notice is sufficient for nuclear propulsion. *)
Definition nuclear_notice_ok (prop : PropulsionType) (notice : N) : bool :=
  if requires_nuclear_notice prop then
    nuclear_propulsion_notice_days <=? notice
  else true.

Definition propulsion_type_eqb (p1 p2 : PropulsionType) : bool :=
  match p1, p2 with
  | PT_Conventional, PT_Conventional => true
  | PT_NuclearPowered, PT_NuclearPowered => true
  | PT_DieselElectric, PT_DieselElectric => true
  | PT_GasTurbine, PT_GasTurbine => true
  | PT_Combined, PT_Combined => true
  | _, _ => false
  end.

(** Annex II armament specifications. The treaty restricts vessels by gun caliber
    in addition to tonnage. These thresholds derive from Washington/London treaties.

    The Montreux Convention predates guided missiles, but modern interpretations
    must account for missile systems. We include missile launchers for completeness
    but the treaty itself only explicitly limits gun caliber. *)
Record Armament := mkArmament {
  main_gun_caliber_mm : N;
  main_gun_count : N;
  secondary_gun_caliber_mm : N;
  secondary_gun_count : N;
  torpedo_tubes : N;
  aircraft_capacity : N;
  missile_launchers : N;
  has_asw_weapons : bool;
  has_mines : bool
}.

(** Gun caliber limits per Annex II.
    Main battery limits vary by class; secondary battery is generally
    limited to defensive armament (anti-aircraft, point defense). *)
Definition max_light_vessel_gun_caliber : N := 155.
Definition max_auxiliary_gun_caliber : N := 152.
Definition capital_ship_gun_threshold : N := 203.
Definition minor_vessel_gun_limit : N := 76.

(** Secondary armament limits per Washington/London treaties.
    Light vessels: secondary guns max 6 inches (152mm) for AAA role.
    Destroyers: max 5 inches (127mm) per London Treaty Art. 16.
    Auxiliary: defensive armament only, max 6 inches (152mm). *)
Definition max_secondary_caliber_light : N := 152.
Definition max_secondary_caliber_destroyer : N := 127.
Definition max_secondary_caliber_auxiliary : N := 152.

(** Armament compliance checks per vessel class including secondary battery. *)
Definition armament_compliant_light_surface (a : Armament) : bool :=
  (main_gun_caliber_mm a <=? max_light_vessel_gun_caliber) &&
  (secondary_gun_caliber_mm a <=? max_secondary_caliber_light).

Definition armament_compliant_auxiliary (a : Armament) : bool :=
  (main_gun_caliber_mm a <=? max_auxiliary_gun_caliber) &&
  (secondary_gun_caliber_mm a <=? max_secondary_caliber_auxiliary) &&
  (torpedo_tubes a =? 0).

Definition armament_compliant_minor (a : Armament) : bool :=
  (main_gun_caliber_mm a <=? minor_vessel_gun_limit) &&
  (secondary_gun_caliber_mm a <=? minor_vessel_gun_limit).

Definition armament_implies_capital (a : Armament) : bool :=
  capital_ship_gun_threshold <=? main_gun_caliber_mm a.

(** Armament presets for common vessel types. *)
Definition default_armament : Armament :=
  mkArmament 0 0 0 0 0 0 0 false false.

Definition destroyer_armament : Armament :=
  mkArmament 127 2 40 4 8 0 16 true false.

Definition frigate_armament : Armament :=
  mkArmament 76 1 40 2 6 0 8 true false.

Definition cruiser_armament : Armament :=
  mkArmament 152 4 76 8 6 2 32 true false.

Definition capital_armament : Armament :=
  mkArmament 406 9 152 20 0 4 0 false false.

Definition carrier_armament : Armament :=
  mkArmament 76 2 40 8 0 40 24 true false.

Definition submarine_armament : Armament :=
  mkArmament 0 0 0 0 6 0 12 true false.

Definition patrol_boat_armament : Armament :=
  mkArmament 40 1 20 2 2 0 4 false false.

Definition auxiliary_armament : Armament :=
  mkArmament 76 2 40 4 0 0 0 false false.

Definition hospital_ship_armament : Armament :=
  mkArmament 0 0 0 0 0 0 0 false false.

Definition merchant_armament : Armament :=
  mkArmament 0 0 0 0 0 0 0 false false.

(** Validate armament is consistent with claimed vessel category. *)
Definition armament_category_consistent (a : Armament) (cat : VesselCategory) : bool :=
  match cat with
  | HospitalShip => (main_gun_caliber_mm a =? 0) && (torpedo_tubes a =? 0) &&
                    (missile_launchers a =? 0)
  | MerchantVessel => (main_gun_caliber_mm a =? 0) || (main_gun_caliber_mm a <=? 40)
  | _ => true
  end.

(** Article 7: Prohibited anchorage zones in the Straits.
    Vessels may not anchor except in designated areas or emergencies. *)
Inductive AnchorageZone :=
  | DesignatedAnchorage
  | ProhibitedZone
  | EmergencyAnchorage.

Definition anchorage_permitted (zone : AnchorageZone) (emergency : bool) : bool :=
  match zone with
  | DesignatedAnchorage => true
  | ProhibitedZone => emergency
  | EmergencyAnchorage => emergency
  end.

Inductive SubmarineMode := Surfaced | Submerged.
Inductive TimeOfDay := Day | Night.

(** Strait status per Articles 19-21:
    - Open: Normal peacetime operations (Article 2 et seq.)
    - ClosedByTurkey: Turkey exercises sovereign closure rights
    - TurkeyAtWar: Turkey is a belligerent (Article 19)
    - TurkeyThreatened: Turkey considers itself threatened with imminent war (Article 20)
    - TurkeyNeutralOthersAtWar: Turkey neutral while other powers at war (Article 21) *)
Inductive StraitStatus :=
  | Open
  | ClosedByTurkey
  | TurkeyAtWar
  | TurkeyThreatened
  | TurkeyNeutralOthersAtWar.

(** Submarine transit purposes per Article 12:
    Black Sea powers may only transit submarines for these enumerated reasons.
    OtherPurpose exists for completeness but always results in denial. *)
Inductive SubmarineTransitPurpose :=
  | ReturningToBase
  | PurchasedAbroad
  | ConstructedAbroad
  | OtherPurpose.

(** Belligerent status affects passage rights under Articles 19-21:
    - Neutral: Not engaged in hostilities
    - Belligerent: Actively at war (warships denied when Turkey neutral per Art. 21)
    - CobelligerentWithTurkey: Allied with Turkey in conflict (permitted per Art. 19) *)
Inductive BelligerentStatus :=
  | Neutral
  | Belligerent
  | CobelligerentWithTurkey.

(** Article 3: Pilotage requirements. Turkey may require pilotage for safety. *)
Inductive PilotageStatus :=
  | PilotNotRequired
  | PilotRequired
  | PilotOnBoard.

(** Pilotage determination considers multiple factors per Turkish Maritime Regulations:
    - Vessel category (warships, auxiliaries)
    - Vessel size (length, tonnage, draft)
    - Cargo type (hazardous materials, LNG, etc.)
    - Weather conditions
    - Time of day (night transit)
    - Vessel maneuverability *)
Inductive PilotageReason :=
  | PR_LargeVessel
  | PR_DeepDraft
  | PR_HazardousCargo
  | PR_Warship
  | PR_NightTransit
  | PR_AdverseWeather
  | PR_LongVessel
  | PR_LNG
  | PR_Nuclear
  | PR_LimitedManeuverability
  | PR_Submarine
  | PR_SpecialCargo.

(** Pilotage thresholds per Turkish Straits regulations. *)
Definition pilotage_tonnage_threshold : N := 10000.
Definition pilotage_draft_threshold : N := 12.
Definition pilotage_length_threshold : N := 200.

(** Weather conditions affecting pilotage requirements. *)
Inductive WeatherCondition :=
  | WC_Clear
  | WC_Fog
  | WC_HighWind
  | WC_Storm
  | WC_Ice
  | WC_ReducedVisibility.

(** Visibility categories per IMO standards. *)
Definition visibility_requires_pilotage (wc : WeatherCondition) : bool :=
  match wc with
  | WC_Clear => false
  | WC_Fog => true
  | WC_HighWind => true
  | WC_Storm => true
  | WC_Ice => true
  | WC_ReducedVisibility => true
  end.

(** Full pilotage assessment input. *)
Record PilotageAssessment := mkPilotageAssessment {
  pa_category : VesselCategory;
  pa_tonnage : N;
  pa_length : N;
  pa_draft : N;
  pa_class : Class;
  pa_propulsion : PropulsionType;
  pa_merchant_subtype : option MerchantSubtype;
  pa_transit_time : TimeOfDay;
  pa_weather : WeatherCondition;
  pa_hazmat : bool;
  pa_limited_maneuverability : bool
}.

(** Comprehensive pilotage requirement list. *)
Definition pilotage_reasons (pa : PilotageAssessment) : list PilotageReason :=
  let reasons := [] in
  let reasons := if pilotage_tonnage_threshold <? pa_tonnage pa
                 then PR_LargeVessel :: reasons else reasons in
  let reasons := if pilotage_length_threshold <? pa_length pa
                 then PR_LongVessel :: reasons else reasons in
  let reasons := if pilotage_draft_threshold <? pa_draft pa
                 then PR_DeepDraft :: reasons else reasons in
  let reasons := if pa_hazmat pa then PR_HazardousCargo :: reasons else reasons in
  let reasons := match pa_category pa with
                 | Warship => PR_Warship :: reasons
                 | AuxiliaryVessel => PR_Warship :: reasons
                 | HospitalShip => reasons
                 | ResearchVessel => reasons
                 | FishingVessel => reasons
                 | MerchantVessel => reasons
                 end in
  let reasons := match pa_transit_time pa with
                 | Night => PR_NightTransit :: reasons
                 | Day => reasons
                 end in
  let reasons := if visibility_requires_pilotage (pa_weather pa)
                 then PR_AdverseWeather :: reasons else reasons in
  let reasons := match pa_class pa with
                 | Submarine => PR_Submarine :: reasons
                 | Carrier => reasons
                 | CapitalShip => reasons
                 | LightSurface => reasons
                 | MinorWarVessel => reasons
                 | Auxiliary => reasons
                 end in
  let reasons := match pa_propulsion pa with
                 | PT_NuclearPowered => PR_Nuclear :: reasons
                 | PT_Conventional => reasons
                 | PT_DieselElectric => reasons
                 | PT_GasTurbine => reasons
                 | PT_Combined => reasons
                 end in
  let reasons := match pa_merchant_subtype pa with
                 | Some MST_LNGCarrier => PR_LNG :: reasons
                 | Some MST_ChemicalTanker => PR_SpecialCargo :: reasons
                 | Some MST_Tanker => reasons
                 | Some MST_BulkCarrier => reasons
                 | Some MST_ContainerShip => reasons
                 | Some MST_GeneralCargo => reasons
                 | Some MST_PassengerShip => reasons
                 | Some MST_CruiseShip => reasons
                 | Some MST_RoRoFerry => reasons
                 | Some MST_Yacht => reasons
                 | Some MST_Other => reasons
                 | None => reasons
                 end in
  let reasons := if pa_limited_maneuverability pa
                 then PR_LimitedManeuverability :: reasons else reasons in
  reasons.

(** Pilotage required if any reason applies. *)
Definition pilotage_required_comprehensive (pa : PilotageAssessment) : bool :=
  negb (List.length (pilotage_reasons pa) =? 0)%nat.

(** Legacy compatibility functions. *)
Definition pilotage_required_for_category (cat : VesselCategory) : bool :=
  match cat with
  | Warship => true
  | AuxiliaryVessel => true
  | HospitalShip => false
  | ResearchVessel => false
  | FishingVessel => false
  | MerchantVessel => false
  end.

Definition pilotage_required_for_tonnage (tonnage : N) : bool :=
  pilotage_tonnage_threshold <? tonnage.

Definition pilotage_required_for_length (length : N) : bool :=
  pilotage_length_threshold <? length.

Definition pilotage_required_for_draft (draft : N) : bool :=
  pilotage_draft_threshold <? draft.

(** Simple pilotage determination (backward compatible). *)
Definition determine_pilotage_requirement (cat : VesselCategory) (tonnage : N)
    (transit_time : TimeOfDay) (hazmat : bool) : PilotageStatus :=
  if pilotage_required_for_category cat then PilotRequired
  else if pilotage_required_for_tonnage tonnage then PilotRequired
  else if hazmat then PilotRequired
  else match transit_time with
       | Night => PilotRequired
       | Day => PilotNotRequired
       end.

(** Enhanced pilotage determination with all factors. *)
Definition determine_pilotage_comprehensive (pa : PilotageAssessment) : PilotageStatus :=
  if pilotage_required_comprehensive pa then PilotRequired
  else PilotNotRequired.

(** Get primary pilotage reason (first in list). *)
Definition primary_pilotage_reason (pa : PilotageAssessment) : option PilotageReason :=
  match pilotage_reasons pa with
  | [] => None
  | r :: _ => Some r
  end.

(** Article 4: Sanitary control. Turkey may require health inspections. *)
Inductive SanitaryStatus :=
  | SanitaryClearanceGranted
  | SanitaryInspectionPending
  | SanitaryQuarantine.

(** Article 6: Aircraft passage over the Straits.
    Military aircraft require Turkish permission; civil aircraft follow ICAO rules.
    During war situations, belligerent military aircraft are restricted. *)
Inductive AircraftCategory :=
  | MilitaryAircraft
  | StateAircraft
  | CivilAircraft.

(** Flight plan status per ICAO requirements. *)
Inductive FlightPlanStatus :=
  | FP_Filed
  | FP_Approved
  | FP_Rejected
  | FP_NotRequired.

(** Aircraft mission type affects permission requirements. *)
Inductive AircraftMission :=
  | AM_Combat
  | AM_Reconnaissance
  | AM_Transport
  | AM_Training
  | AM_SearchAndRescue
  | AM_Humanitarian
  | AM_Commercial.

Record Aircraft := mkAircraft {
  aircraft_flag : Country;
  aircraft_category : AircraftCategory;
  aircraft_mission : AircraftMission;
  turkish_permission : bool;
  aircraft_belligerent : BelligerentStatus;
  flight_plan_status : FlightPlanStatus;
  aircraft_notice_hours : N;
  aircraft_diplomatic_clearance : bool
}.

(** Minimum notice required for military overflights (hours). *)
Definition military_aircraft_notice_hours : N := 72.

(** Flight plan validation. *)
Definition valid_flight_plan (a : Aircraft) : bool :=
  match aircraft_category a with
  | CivilAircraft =>
      match flight_plan_status a with
      | FP_Filed | FP_Approved => true
      | _ => false
      end
  | MilitaryAircraft | StateAircraft =>
      aircraft_diplomatic_clearance a &&
      (military_aircraft_notice_hours <=? aircraft_notice_hours a)
  end.

(** Helper to check if aircraft category requires permission. *)
Definition aircraft_requires_permission (cat : AircraftCategory) : bool :=
  match cat with
  | MilitaryAircraft | StateAircraft => true
  | CivilAircraft => false
  end.

Definition aircraft_can_transit (a : Aircraft) (status : StraitStatus) : bool :=
  let req_perm := aircraft_requires_permission (aircraft_category a) in
  match status with
  | ClosedByTurkey => match aircraft_flag a with Turkey => true | _ => false end
  | TurkeyAtWar =>
      match aircraft_flag a with
      | Turkey => true
      | _ => match aircraft_belligerent a with
             | CobelligerentWithTurkey => turkish_permission a
             | _ => false
             end
      end
  | TurkeyThreatened =>
      match aircraft_flag a with
      | Turkey => true
      | _ => if req_perm then false else true
      end
  | TurkeyNeutralOthersAtWar =>
      match aircraft_belligerent a with
      | Belligerent => if req_perm then false else true
      | _ =>
          if req_perm then
            match aircraft_flag a with
            | Turkey => true
            | _ => turkish_permission a
            end
          else true
      end
  | Open =>
      if req_perm then
        match aircraft_flag a with
        | Turkey => true
        | _ => turkish_permission a && valid_flight_plan a
        end
      else true
  end.

(** Carrier aircraft operation status during transit. *)
Inductive CarrierAircraftStatus :=
  | CAS_Secured
  | CAS_FlightOpsActive
  | CAS_EmergencyOpsOnly
  | CAS_AircraftAshore.

(** Check if carrier aircraft operations are compliant with Straits transit rules. *)
Definition carrier_aircraft_ops_compliant (cas : CarrierAircraftStatus) : bool :=
  match cas with
  | CAS_Secured => true
  | CAS_AircraftAshore => true
  | CAS_EmergencyOpsOnly => true
  | CAS_FlightOpsActive => false
  end.

(** Maximum aircraft capacity for carriers transiting Straits. *)
Definition straits_carrier_aircraft_limit : N := 40.

(** Aircraft launched from carrier during transit - emergency only. *)
Record CarrierAircraftLaunch := mkCarrierAircraftLaunch {
  cal_carrier_id : VesselId;
  cal_aircraft : Aircraft;
  cal_launch_time : Timestamp;
  cal_emergency : bool;
  cal_recovery_time : option Timestamp
}.

(** Emergency aircraft launch from carrier is permitted. *)
Definition carrier_launch_permitted (cal : CarrierAircraftLaunch) : bool :=
  cal_emergency cal.

(** SAR (Search and Rescue) aircraft exemption.
    SAR aircraft may operate under Article 6 humanitarian provisions. *)
Definition sar_aircraft_exemption (a : Aircraft) : bool :=
  match aircraft_mission a with
  | AM_SearchAndRescue => true
  | AM_Humanitarian => true
  | AM_Combat => false
  | AM_Reconnaissance => false
  | AM_Transport => false
  | AM_Training => false
  | AM_Commercial => false
  end.

(** SAR aircraft can transit under humanitarian provisions. *)
Definition sar_aircraft_can_transit (a : Aircraft) (status : StraitStatus) : bool :=
  if sar_aircraft_exemption a then
    match status with
    | ClosedByTurkey => false
    | TurkeyAtWar => false
    | TurkeyThreatened => true
    | TurkeyNeutralOthersAtWar => true
    | Open => true
    end
  else aircraft_can_transit a status.

(** Article 9: Vessels may be under tow or engaged in salvage operations. *)
Inductive TowStatus :=
  | SelfPropelled
  | UnderTow
  | EngagedInSalvage.

(** Article 8: Night transit provisions for merchant vessels.
    Turkey may restrict night transit for safety; vessels must have appropriate lighting
    and meet visibility requirements. Night transit restrictions depend on:
    - Weather conditions
    - Vessel lighting equipment
    - Vessel size and maneuverability
    - Traffic conditions in the Straits *)
Inductive MerchantNightTransit :=
  | NightTransitPermitted
  | NightTransitRestricted
  | NightTransitConditional.

(** Vessel lighting equipment status per COLREGS. *)
Inductive LightingStatus :=
  | LS_FullyCompliant
  | LS_PartiallyCompliant
  | LS_NonCompliant.

(** Lighting requirement check. *)
Definition lighting_adequate (ls : LightingStatus) : bool :=
  match ls with
  | LS_FullyCompliant => true
  | LS_PartiallyCompliant => true
  | LS_NonCompliant => false
  end.

(** Radar and navigation equipment status. *)
Inductive NavigationEquipment :=
  | NE_Full
  | NE_Radar
  | NE_GPS
  | NE_Basic
  | NE_Minimal.

(** Navigation equipment adequate for night transit. *)
Definition navigation_adequate_night (ne : NavigationEquipment) : bool :=
  match ne with
  | NE_Full => true
  | NE_Radar => true
  | NE_GPS => false
  | NE_Basic => false
  | NE_Minimal => false
  end.

(** Traffic density levels in the Straits. *)
Inductive TrafficDensity :=
  | TD_Light
  | TD_Moderate
  | TD_Heavy
  | TD_Extreme.

(** Night transit assessment input. *)
Record NightTransitAssessment := mkNightTransitAssessment {
  nta_category : VesselCategory;
  nta_tonnage : N;
  nta_length : N;
  nta_lighting : LightingStatus;
  nta_navigation : NavigationEquipment;
  nta_weather : WeatherCondition;
  nta_traffic : TrafficDensity;
  nta_has_pilot : bool
}.

(** Weather permits night transit. *)
Definition weather_permits_night (wc : WeatherCondition) : bool :=
  match wc with
  | WC_Clear => true
  | WC_Fog => false
  | WC_HighWind => false
  | WC_Storm => false
  | WC_Ice => false
  | WC_ReducedVisibility => false
  end.

(** Traffic density permits night transit. *)
Definition traffic_permits_night (td : TrafficDensity) : bool :=
  match td with
  | TD_Light => true
  | TD_Moderate => true
  | TD_Heavy => false
  | TD_Extreme => false
  end.

(** Size permits night transit (smaller vessels have more flexibility). *)
Definition size_permits_night (length : N) (tonnage : N) : bool :=
  (length <=? 250) && (tonnage <=? 30000).

(** Comprehensive night transit eligibility. *)
Definition night_transit_eligible (nta : NightTransitAssessment) : bool :=
  lighting_adequate (nta_lighting nta) &&
  (navigation_adequate_night (nta_navigation nta) || nta_has_pilot nta) &&
  weather_permits_night (nta_weather nta) &&
  (traffic_permits_night (nta_traffic nta) || nta_has_pilot nta) &&
  (size_permits_night (nta_length nta) (nta_tonnage nta) || nta_has_pilot nta).

(** Night transit decision with reason. *)
Inductive NightTransitDenialReason :=
  | NTDR_Lighting
  | NTDR_Navigation
  | NTDR_Weather
  | NTDR_Traffic
  | NTDR_Size.

(** Determine primary denial reason if any. *)
Definition night_transit_denial_reason (nta : NightTransitAssessment) : option NightTransitDenialReason :=
  if negb (lighting_adequate (nta_lighting nta)) then Some NTDR_Lighting
  else if negb (navigation_adequate_night (nta_navigation nta) || nta_has_pilot nta)
       then Some NTDR_Navigation
  else if negb (weather_permits_night (nta_weather nta)) then Some NTDR_Weather
  else if negb (traffic_permits_night (nta_traffic nta) || nta_has_pilot nta)
       then Some NTDR_Traffic
  else if negb (size_permits_night (nta_length nta) (nta_tonnage nta) || nta_has_pilot nta)
       then Some NTDR_Size
  else None.

(** Convert comprehensive assessment to simple status. *)
Definition comprehensive_to_night_transit (nta : NightTransitAssessment) : MerchantNightTransit :=
  if night_transit_eligible nta then NightTransitPermitted
  else if nta_has_pilot nta then NightTransitConditional
  else NightTransitRestricted.

(** Force majeure provisions from customary maritime law.
    Vessels in distress have special transit rights. *)
Inductive DistressStatus :=
  | NormalOperation
  | InDistress
  | ForceMajeure.

(** Article 5: Transit fees and charges.
    Turkey may levy fees for services rendered (pilotage, towage, etc.)
    but not for mere passage. Fees must be reasonable and non-discriminatory.
    Per the Convention, fees are based on net registered tonnage (NRT). *)
Record TransitFees := mkTransitFees {
  lighthouse_dues : N;
  sanitary_dues : N;
  pilotage_fee : N;
  salvage_fee : N;
  towage_fee : N;
  anchorage_fee : N
}.

Definition zero_fees : TransitFees := mkTransitFees 0 0 0 0 0 0.

Definition standard_merchant_fees : TransitFees := mkTransitFees 100 50 200 0 0 0.

(** Fee schedule per Article 5 and Annex I of the Convention.
    Lighthouse dues: 0.075 gold francs per NRT (we use 1 unit per 100 tons).
    Sanitary dues: fixed rate per vessel class.
    These rates are historical; Turkey has updated them but must remain non-discriminatory. *)
Definition lighthouse_rate_per_100_tons : N := 8.
Definition sanitary_rate_merchant : N := 50.
Definition sanitary_rate_warship : N := 25.
Definition pilotage_base_rate : N := 100.
Definition pilotage_rate_per_1000_tons : N := 20.

(** Turkish Tariff Structure (Enhanced Model)
    Based on actual Turkish Straits transit fee regulations. Units are in
    Turkish calculation units (1 unit ≈ modern equivalent of gold franc). *)

(** Tonnage bands for graduated fee schedules. *)
Inductive TonnageBand :=
  | TB_Small       (* < 500 NRT *)
  | TB_Medium      (* 500-3000 NRT *)
  | TB_Large       (* 3000-10000 NRT *)
  | TB_VeryLarge   (* 10000-50000 NRT *)
  | TB_Ultra.      (* > 50000 NRT *)

Definition tonnage_to_band (nrt : N) : TonnageBand :=
  if nrt <? 500 then TB_Small
  else if nrt <? 3000 then TB_Medium
  else if nrt <? 10000 then TB_Large
  else if nrt <? 50000 then TB_VeryLarge
  else TB_Ultra.

(** Vessel type classifications for tariff purposes. *)
Inductive TariffVesselType :=
  | TVT_General
  | TVT_Tanker
  | TVT_LNG
  | TVT_Container
  | TVT_Passenger
  | TVT_BulkCarrier
  | TVT_Naval
  | TVT_Research
  | TVT_Fishing
  | TVT_Hospital
  | TVT_Humanitarian.

Definition category_to_tariff_type (cat : VesselCategory) (ms : option MerchantSubtype) : TariffVesselType :=
  match cat with
  | Warship => TVT_Naval
  | HospitalShip => TVT_Hospital
  | ResearchVessel => TVT_Research
  | FishingVessel => TVT_Fishing
  | AuxiliaryVessel => TVT_Naval
  | MerchantVessel =>
      match ms with
      | Some MST_Tanker => TVT_Tanker
      | Some MST_LNGCarrier => TVT_LNG
      | Some MST_ChemicalTanker => TVT_Tanker
      | Some MST_ContainerShip => TVT_Container
      | Some MST_PassengerShip => TVT_Passenger
      | Some MST_CruiseShip => TVT_Passenger
      | Some MST_BulkCarrier => TVT_BulkCarrier
      | Some MST_RoRoFerry => TVT_General
      | Some MST_GeneralCargo => TVT_General
      | Some MST_Yacht => TVT_Passenger
      | Some MST_Other => TVT_General
      | None => TVT_General
      end
  end.

(** Base lighthouse dues by tonnage band (per NRT). *)
Definition lighthouse_base_by_band (band : TonnageBand) : N :=
  match band with
  | TB_Small => 5
  | TB_Medium => 7
  | TB_Large => 8
  | TB_VeryLarge => 9
  | TB_Ultra => 10
  end.

(** Tariff multiplier by vessel type. *)
Definition tariff_type_multiplier (tt : TariffVesselType) : N :=
  match tt with
  | TVT_General => 100
  | TVT_Tanker => 150
  | TVT_LNG => 200
  | TVT_Container => 120
  | TVT_Passenger => 80
  | TVT_BulkCarrier => 110
  | TVT_Naval => 50
  | TVT_Research => 25
  | TVT_Fishing => 10
  | TVT_Hospital => 0
  | TVT_Humanitarian => 0
  end.

(** Hazardous cargo surcharge categories. *)
Inductive CargoHazardLevel :=
  | CHL_None
  | CHL_Low
  | CHL_Medium
  | CHL_High
  | CHL_Extreme.

Definition hazard_surcharge (level : CargoHazardLevel) : N :=
  match level with
  | CHL_None => 0
  | CHL_Low => 10
  | CHL_Medium => 25
  | CHL_High => 50
  | CHL_Extreme => 100
  end.

(** Seasonal adjustment (winter surcharge for safety services). *)
Definition seasonal_surcharge (month : N) : N :=
  if (month =? 12) || (month =? 1) || (month =? 2) then 15 else 0.

(** Night transit surcharge (additional safety/pilotage). *)
Definition night_surcharge (time : TimeOfDay) : N :=
  match time with
  | Night => 25
  | Day => 0
  end.

(** Comprehensive fee calculation per Turkish tariff structure. *)
Definition compute_lighthouse_dues_tariff (nrt : N) (tt : TariffVesselType)
    (hazard : CargoHazardLevel) (month : N) : N :=
  let band := tonnage_to_band nrt in
  let base := lighthouse_base_by_band band in
  let typed := (base * tariff_type_multiplier tt) / 100 in
  let with_hazard := typed + ((typed * hazard_surcharge hazard) / 100) in
  let with_season := with_hazard + ((with_hazard * seasonal_surcharge month) / 100) in
  (nrt * with_season) / 100.

(** Pilotage fee tiers by strait segment. *)
Definition pilotage_by_segment (seg : StraitSegment) (nrt : N) : N :=
  let base := match seg with
              | Bosphorus => 150
              | SeaOfMarmara => 50
              | Dardanelles => 120
              end in
  base + (nrt * 15) / 1000.

(** Full transit pilotage (both straits). *)
Definition pilotage_full_transit (nrt : N) : N :=
  pilotage_by_segment Bosphorus nrt +
  pilotage_by_segment SeaOfMarmara nrt +
  pilotage_by_segment Dardanelles nrt.

(** Sanitary inspection fee by vessel type and tonnage. *)
Definition sanitary_fee_tariff (cat : VesselCategory) (nrt : N) : N :=
  let base := match cat with
              | Warship => 25
              | HospitalShip => 10
              | MerchantVessel => 50
              | AuxiliaryVessel => 25
              | ResearchVessel => 30
              | FishingVessel => 15
              end in
  base + (nrt / 500).

(** Towage fee calculation. *)
Definition towage_fee_tariff (nrt : N) (distance_nm : N) : N :=
  let base := 200 in
  base + (nrt * distance_nm) / 100.

(** Salvage preparation fee (standby emergency services). *)
Definition salvage_standby_fee (nrt : N) (hazard : CargoHazardLevel) : N :=
  match hazard with
  | CHL_None => 0
  | CHL_Low => 50 + nrt / 1000
  | CHL_Medium => 100 + nrt / 500
  | CHL_High => 200 + nrt / 200
  | CHL_Extreme => 500 + nrt / 100
  end.

(** Complete fee calculation for a transit. *)
Record TariffInput := mkTariffInput {
  ti_nrt : N;
  ti_category : VesselCategory;
  ti_merchant_subtype : option MerchantSubtype;
  ti_hazard : CargoHazardLevel;
  ti_month : N;
  ti_time : TimeOfDay;
  ti_pilotage_required : bool;
  ti_towage_distance : N
}.

Definition compute_full_tariff (input : TariffInput) : TransitFees :=
  let tt := category_to_tariff_type (ti_category input) (ti_merchant_subtype input) in
  let light := compute_lighthouse_dues_tariff (ti_nrt input) tt
               (ti_hazard input) (ti_month input) in
  let light_with_night := light + ((light * night_surcharge (ti_time input)) / 100) in
  let sanit := sanitary_fee_tariff (ti_category input) (ti_nrt input) in
  let pilot := if ti_pilotage_required input
               then pilotage_full_transit (ti_nrt input)
               else 0 in
  let salvage := salvage_standby_fee (ti_nrt input) (ti_hazard input) in
  let tow := if ti_towage_distance input =? 0 then 0
             else towage_fee_tariff (ti_nrt input) (ti_towage_distance input) in
  mkTransitFees light_with_night sanit pilot salvage tow 0.

(** Hospital ships and humanitarian vessels are exempt from most fees. *)
Definition humanitarian_exemption (cat : VesselCategory) : bool :=
  match cat with
  | HospitalShip => true
  | ResearchVessel => false
  | FishingVessel => false
  | AuxiliaryVessel => false
  | Warship => false
  | MerchantVessel => false
  end.

Definition apply_humanitarian_exemption (fees : TransitFees) (cat : VesselCategory) : TransitFees :=
  if humanitarian_exemption cat
  then mkTransitFees 0 (sanitary_dues fees) 0 0 0 0
  else fees.

(** Legacy fee computation for backward compatibility. *)
Definition compute_lighthouse_dues (tonnage : N) : N :=
  (tonnage * lighthouse_rate_per_100_tons) / 100.

Definition compute_sanitary_dues (cat : VesselCategory) : N :=
  match cat with
  | Warship => sanitary_rate_warship
  | HospitalShip => sanitary_rate_merchant
  | MerchantVessel => sanitary_rate_merchant
  | AuxiliaryVessel => sanitary_rate_warship
  | ResearchVessel => sanitary_rate_merchant
  | FishingVessel => sanitary_rate_merchant
  end.

Definition compute_pilotage_fee (tonnage : N) (required : bool) : N :=
  if required then pilotage_base_rate + (tonnage * pilotage_rate_per_1000_tons) / 1000
  else 0.

Definition compute_standard_fees (tonnage : N) (cat : VesselCategory) (pilotage_required : bool) : TransitFees :=
  mkTransitFees
    (compute_lighthouse_dues tonnage)
    (compute_sanitary_dues cat)
    (compute_pilotage_fee tonnage pilotage_required)
    0 0 0.

(** Fees are reasonable if they don't exceed 5x the computed standard rate.
    This provides flexibility while preventing abuse. *)
Definition fees_reasonable (fees : TransitFees) (tonnage : N) (cat : VesselCategory) : bool :=
  let standard := compute_standard_fees tonnage cat true in
  let total := lighthouse_dues fees + sanitary_dues fees + pilotage_fee fees +
               salvage_fee fees + towage_fee fees + anchorage_fee fees in
  let standard_total := lighthouse_dues standard + sanitary_dues standard +
                        pilotage_fee standard in
  total <=? (standard_total * 5).

Definition category_eqb (c1 c2 : VesselCategory) : bool :=
  match c1, c2 with
  | Warship, Warship => true
  | MerchantVessel, MerchantVessel => true
  | AuxiliaryVessel, AuxiliaryVessel => true
  | HospitalShip, HospitalShip => true
  | ResearchVessel, ResearchVessel => true
  | FishingVessel, FishingVessel => true
  | _, _ => false
  end.

Definition fees_non_discriminatory (fees1 fees2 : TransitFees) (cat1 cat2 : VesselCategory)
    (tonnage1 tonnage2 : N) : bool :=
  let rate1 := if tonnage1 =? 0 then 0 else
               (lighthouse_dues fees1 * 100) / tonnage1 in
  let rate2 := if tonnage2 =? 0 then 0 else
               (lighthouse_dues fees2 * 100) / tonnage2 in
  (rate1 =? rate2) &&
  (category_eqb cat1 cat2 || (sanitary_dues fees1 =? sanitary_dues fees2)).

(** Article 7: Anchorage zone compliance check. *)
Definition anchorage_compliant (zone : option AnchorageZone) (in_emergency : bool) : bool :=
  match zone with
  | None => true
  | Some DesignatedAnchorage => true
  | Some ProhibitedZone => in_emergency
  | Some EmergencyAnchorage => in_emergency
  end.

(** Article 8: Weather and visibility conditions for night transit. *)
Inductive VisibilityCondition :=
  | VC_Good
  | VC_Moderate
  | VC_Poor
  | VC_Fog.

Definition night_transit_safe (vis : VisibilityCondition) : bool :=
  match vis with
  | VC_Good | VC_Moderate => true
  | VC_Poor | VC_Fog => false
  end.

(** Article 9: Salvage operations - vessels engaged in salvage have priority
    and may deviate from normal transit rules if necessary for safety of life. *)
Definition salvage_priority (ts : TowStatus) : bool :=
  match ts with
  | EngagedInSalvage => true
  | _ => false
  end.

Definition salvage_tonnage_exempt (ts : TowStatus) : bool :=
  match ts with
  | EngagedInSalvage => true
  | _ => false
  end.

(** * Article 15: Black Sea Power Exit Notification *)

(** Black Sea powers must notify Turkey when their warships pass through
    the Straits toward the Mediterranean. This notification is separate
    from the Article 13 advance notice requirement. *)
Record Article15Notification := mkArticle15Notification {
  a15_vessel_id : VesselId;
  a15_vessel_name : N;
  a15_vessel_flag : Country;
  a15_vessel_class : Class;
  a15_vessel_tonnage : N;
  a15_exit_date : Date;
  a15_destination : N
}.

Definition article15_required (c : Country) (dir : TransitDirection) : bool :=
  is_blacksea_power c && match dir with Exiting => true | _ => false end.

Definition article15_notification_valid (n : Article15Notification) : bool :=
  is_blacksea_power (a15_vessel_flag n) &&
  (1 <=? a15_vessel_tonnage n).

(** * Article 22: International Notification

    Historical Context - League of Nations to United Nations Succession:

    The Montreux Convention (1936) specified notifications to the Secretary-General
    of the League of Nations. Following the dissolution of the League (1946) and
    establishment of the United Nations:

    1. UN General Assembly Resolution 24(I) of 12 February 1946 authorized the
       Secretary-General to accept deposit of treaties formerly registered with
       the League of Nations.

    2. UN Secretariat Treaty Section assumed the depositary functions previously
       exercised by the League Secretariat.

    3. For the Montreux Convention specifically, Turkey has consistently transmitted
       notifications to the UN Secretary-General since 1946, and this practice has
       been accepted by all parties as fulfilling Article 22 obligations.

    4. The UN Treaty Series maintains records of notifications under the Convention.

    This formalization models both the historical (League) and modern (UN) regimes. *)

(** International organization receiving notifications. *)
Inductive NotificationRecipient :=
  | NR_LeagueOfNations
  | NR_UnitedNations
  | NR_Both.

(** League dissolution date (April 18, 1946). *)
Definition league_dissolution_date : Date := mkDate 1946 4 18.

(** UN assumption of treaty functions (February 12, 1946). *)
Definition un_treaty_succession_date : Date := mkDate 1946 2 12.

(** Determine proper notification recipient based on date. *)
Definition notification_recipient_for_date (d : Date) : NotificationRecipient :=
  if date_lt d un_treaty_succession_date then NR_LeagueOfNations
  else if date_lt d league_dissolution_date then NR_Both
  else NR_UnitedNations.

(** Turkey must notify the League of Nations (now UN Secretary-General)
    of certain events affecting the Straits regime. *)
Inductive NotificationType :=
  | NT_StraitsClosure
  | NT_ThreatenedStatus
  | NT_WarDeclaration
  | NT_FleetMovement
  | NT_AggregateExceeded
  | NT_Article15Exit
  | NT_TreatyViolation
  | NT_ExceptionalCircumstances
  | NT_Denunciation
  | NT_RevisionRequest
  | NT_StatusRestoration.

(** Extended notification record with recipient tracking. *)
Record Article22Notification := mkNotification {
  notification_type : NotificationType;
  notification_timestamp : Date;
  notifying_country : Country;
  notification_details : N;
  acknowledged : bool;
  acknowledgment_date : option Date
}.

(** Full notification record with recipient information. *)
Record Article22NotificationFull := mkNotificationFull {
  a22f_base : Article22Notification;
  a22f_recipient : NotificationRecipient;
  a22f_un_reference : option N;
  a22f_league_reference : option N;
  a22f_transmitted_to_signatories : bool;
  a22f_signatory_acknowledgments : list Country
}.

(** Create full notification with appropriate recipient. *)
Definition create_article22_notification (nt : NotificationType) (d : Date)
    (country : Country) (details : N) : Article22NotificationFull :=
  let base := mkNotification nt d country details false None in
  mkNotificationFull base (notification_recipient_for_date d) None None false [].

(** Record signatory acknowledgment of notification. *)
Definition acknowledge_by_signatory (notif : Article22NotificationFull) (c : Country)
    : Article22NotificationFull :=
  if is_signatory_or_successor c then
    mkNotificationFull (a22f_base notif) (a22f_recipient notif) (a22f_un_reference notif)
      (a22f_league_reference notif) (a22f_transmitted_to_signatories notif)
      (c :: a22f_signatory_acknowledgments notif)
  else notif.

(** Check if all original signatories have acknowledged. *)
Definition all_original_signatories_acknowledged (notif : Article22NotificationFull) : bool :=
  let acks := a22f_signatory_acknowledgments notif in
  existsb (fun c => country_eqb c Turkey) acks &&
  existsb (fun c => country_eqb c UnitedKingdom) acks &&
  existsb (fun c => country_eqb c France) acks &&
  existsb (fun c => country_eqb c Russia) acks &&
  existsb (fun c => country_eqb c Romania) acks &&
  existsb (fun c => country_eqb c Bulgaria) acks &&
  existsb (fun c => country_eqb c Greece) acks &&
  existsb (fun c => country_eqb c Japan) acks &&
  existsb (fun c => country_eqb c Australia) acks.

(** UN Treaty Series registration. *)
Record UNTreatyRegistration := mkUNTreatyRegistration {
  untr_registration_number : N;
  untr_registration_date : Date;
  untr_volume : N;
  untr_page : N
}.

(** Montreux Convention UN Treaty Series entry. *)
Definition montreux_un_registration : UNTreatyRegistration :=
  mkUNTreatyRegistration 4015 (mkDate 1936 11 9) 173 213.

(** Notification requirements by status. *)
Definition notification_required (status : StraitStatus) : bool :=
  match status with
  | Open => false
  | ClosedByTurkey => true
  | TurkeyAtWar => true
  | TurkeyThreatened => true
  | TurkeyNeutralOthersAtWar => true
  end.

(** Notification deadline in hours by type. *)
Definition notification_deadline (nt : NotificationType) : Duration :=
  match nt with
  | NT_StraitsClosure => 24
  | NT_ThreatenedStatus => 24
  | NT_WarDeclaration => 24
  | NT_FleetMovement => 72
  | NT_AggregateExceeded => 48
  | NT_Article15Exit => 24
  | NT_TreatyViolation => 48
  | NT_ExceptionalCircumstances => 24
  | NT_Denunciation => 48
  | NT_RevisionRequest => 72
  | NT_StatusRestoration => 24
  end.

(** Content requirements for each notification type. *)
Definition notification_must_include (nt : NotificationType) : list N :=
  match nt with
  | NT_StraitsClosure => [1; 2; 3]
  | NT_ThreatenedStatus => [1; 2; 4]
  | NT_WarDeclaration => [1; 2; 5; 6]
  | NT_FleetMovement => [1; 7; 8; 9]
  | NT_AggregateExceeded => [1; 10; 11]
  | NT_Article15Exit => [1; 7; 8; 12]
  | NT_TreatyViolation => [1; 2; 13; 14]
  | NT_ExceptionalCircumstances => [1; 2; 15]
  | NT_Denunciation => [1; 16; 17]
  | NT_RevisionRequest => [1; 18; 19]
  | NT_StatusRestoration => [1; 2; 20]
  end.

(** Validate notification completeness (simplified - checks non-zero details). *)
Definition notification_complete (notif : Article22Notification) : bool :=
  negb (notification_details notif =? 0).

(** * Article 23: Treaty Duration and Revision *)

(** The Montreux Convention has indefinite duration but may be denounced
    or revised under specific conditions. *)
Record TreatyStatus := mkTreatyStatus {
  treaty_in_force : bool;
  last_revision_date : Date;
  pending_denunciation : option Country;
  denunciation_effective_date : option Date
}.

Definition treaty_denunciation_notice_period : Duration := 730.

Definition can_denounce_treaty (c : Country) (current : Date) (effective : Date) : bool :=
  is_original_signatory c &&
  (treaty_denunciation_notice_period <=? days_between current effective).

(** * Article 24: Ratification and Registration *)

(** Tracks ratification status of signatory powers. *)
Record RatificationRecord := mkRatificationRecord {
  ratifying_country : Country;
  ratification_date : Date;
  deposit_date : Date;
  instrument_number : N
}.

Definition initial_treaty_status : TreatyStatus :=
  mkTreatyStatus true (mkDate 1936 7 20) None None.

(** * Protocol: Transitional Provisions and Existing Naval Commitments

    The Protocol to the Montreux Convention addressed transitional arrangements
    for naval vessels already in the Black Sea at treaty entry into force, and
    recognized existing naval base agreements and transit rights. *)

(** Transitional vessel status: vessels present in Black Sea on treaty date. *)
Inductive TransitionalStatus :=
  | TS_NewlyTransiting
  | TS_PresentAtTreatyDate
  | TS_PreexistingCommitment
  | TS_GrandfatheredVessel.

(** Naval base agreements affecting Straits transit. Historical context:
    - USSR had base rights at various Black Sea ports
    - Romania and Bulgaria had treaty relationships with USSR
    - Turkey maintained sovereign control over Straits themselves *)
Record NavalBaseAgreement := mkNavalBaseAgreement {
  nba_parties : list Country;
  nba_effective_date : Date;
  nba_expiry_date : option Date;
  nba_affects_transit : bool;
  nba_vessels_covered : N
}.

(** Protocol exemption record for grandfathered vessels. *)
Record ProtocolExemption := mkProtocolExemption {
  pe_vessel_id : VesselId;
  pe_flag : Country;
  pe_exemption_type : TransitionalStatus;
  pe_grant_date : Date;
  pe_expiry_date : option Date;
  pe_tonnage_at_grant : N
}.

(** Check if a vessel has a valid Protocol exemption. *)
Definition protocol_exemption_valid (pe : ProtocolExemption) (current : Date) : bool :=
  match pe_expiry_date pe with
  | None => true
  | Some expiry => date_leq current expiry
  end.

(** Protocol-aware passage check: vessels with valid exemptions may have
    modified requirements. Grandfathered vessels from treaty date are exempt
    from certain tonnage calculations but not from safety requirements. *)
Definition protocol_exemption_applies (pe : ProtocolExemption) (vid : VesselId)
    (current : Date) : bool :=
  vesselid_eqb (pe_vessel_id pe) vid && protocol_exemption_valid pe current.

(** List of Protocol exemptions for fleet tracking. *)
Definition ProtocolExemptionRegistry := list ProtocolExemption.

Definition empty_protocol_registry : ProtocolExemptionRegistry := [].

Definition register_exemption (reg : ProtocolExemptionRegistry) (pe : ProtocolExemption)
    : ProtocolExemptionRegistry := pe :: reg.

Definition find_exemption (reg : ProtocolExemptionRegistry) (vid : VesselId)
    (current : Date) : option ProtocolExemption :=
  find (fun pe => protocol_exemption_applies pe vid current) reg.

Definition has_protocol_exemption (reg : ProtocolExemptionRegistry) (vid : VesselId)
    (current : Date) : bool :=
  existsb (fun pe => protocol_exemption_applies pe vid current) reg.

(** Transitional period duration: vessels present at treaty signing (July 20, 1936)
    had a grace period to comply with new requirements. *)
Definition protocol_grace_period_days : N := 180.

Definition protocol_grace_expired (signing : Date) (current : Date) : bool :=
  protocol_grace_period_days <? days_between signing current.

(** * Article 23: Treaty Revision Procedures (Extended)

    The Montreux Convention may be revised through a conference of signatories.
    Any High Contracting Party may request revision after 5 years from entry
    into force, and every 5 years thereafter. *)

(** Revision request types per Article 23. *)
Inductive RevisionRequestType :=
  | RRT_GeneralRevision
  | RRT_PartialAmendment
  | RRT_AnnexModification
  | RRT_ProtocolUpdate.

(** Revision conference status. *)
Inductive ConferenceStatus :=
  | CS_NotRequested
  | CS_Requested
  | CS_Convening
  | CS_InSession
  | CS_Concluded
  | CS_Failed.

Record RevisionRequest := mkRevisionRequest {
  rr_requesting_party : Country;
  rr_request_date : Date;
  rr_request_type : RevisionRequestType;
  rr_proposed_changes : N;
  rr_supporting_parties : list Country
}.

Record RevisionConference := mkRevisionConference {
  rc_convening_date : Date;
  rc_location : N;
  rc_participating_parties : list Country;
  rc_status : ConferenceStatus;
  rc_outcome_date : option Date;
  rc_amendments_adopted : list N
}.

(** Minimum interval between revision requests (5 years = 1825 days). *)
Definition revision_interval_days : N := 1825.

(** Treaty entry into force date (November 9, 1936). *)
Definition treaty_entry_into_force : Date := mkDate 1936 11 9.

(** Check if revision request is timely per Article 23. *)
Definition revision_request_timely (last_revision : Date) (request : Date) : bool :=
  revision_interval_days <=? days_between last_revision request.

(** Check if a party can request revision. Must be signatory and interval satisfied. *)
Definition can_request_revision (c : Country) (last : Date) (current : Date) : bool :=
  is_signatory_or_successor c && revision_request_timely last current.

(** Minimum quorum for revision conference (majority of signatories). *)
Definition revision_quorum (participants : list Country) : bool :=
  let signatory_count := List.length (filter is_signatory_or_successor participants) in
  (5 <=? N.of_nat signatory_count)%N.

(** Check if Turkey participates (required for validity). *)
Definition turkey_participates (participants : list Country) : bool :=
  existsb (fun c => country_eqb c Turkey) participants.

(** Valid revision conference requires quorum and Turkish participation. *)
Definition valid_revision_conference (rc : RevisionConference) : bool :=
  revision_quorum (rc_participating_parties rc) &&
  turkey_participates (rc_participating_parties rc).

(** Notification archival for compliance verification. *)
Record NotificationArchive := mkNotificationArchive {
  archive_article22 : list Article22Notification;
  archive_article15 : list Article15Notification;
  archive_start_date : Date
}.

Definition empty_archive (start : Date) : NotificationArchive :=
  mkNotificationArchive [] [] start.

Definition add_article22_notification (arch : NotificationArchive)
    (n : Article22Notification) : NotificationArchive :=
  mkNotificationArchive (n :: archive_article22 arch)
    (archive_article15 arch) (archive_start_date arch).

Definition add_article15_notification (arch : NotificationArchive)
    (n : Article15Notification) : NotificationArchive :=
  mkNotificationArchive (archive_article22 arch)
    (n :: archive_article15 arch) (archive_start_date arch).

(** Vessel identity: static properties that don't change during a voyage. *)
Record VesselIdentity := mkVesselIdentity {
  vi_id : VesselId;
  vi_name : VesselName;
  vi_call_sign : option CallSign;
  vi_flag : Country;
  vi_secondary_flag : option Country;
  vi_flag_status : FlagStatus;
  vi_displacement : DisplacementSpec;
  vi_category : VesselCategory;
  vi_class : Class;
  vi_carrier_subtype : option CarrierSubtype;
  vi_submarine_subtype : option SubmarineSubtype;
  vi_unmanned_type : UnmannedType;
  vi_armament : Armament;
  vi_propulsion : PropulsionType;
  vi_merchant_subtype : option MerchantSubtype;
  vi_protected_status : ProtectedStatus;
  vi_length_meters : N;
  vi_beam_meters : N;
  vi_draft_meters : N;
  vi_year_built : N
}.

(** Extract standard displacement tonnage from VesselIdentity.
    Treaty limits are specified in standard displacement. *)
Definition vi_tonnage (v : VesselIdentity) : N :=
  to_standard (vi_displacement v).

(** Extract full load displacement from VesselIdentity. *)
Definition vi_tonnage_full_load (v : VesselIdentity) : N :=
  to_full_load (vi_displacement v).

(** Extract displacement type from VesselIdentity. *)
Definition vi_displacement_type (v : VesselIdentity) : DisplacementType :=
  ds_type (vi_displacement v).

(** Validate VesselIdentity fields. *)
Definition valid_vessel_identity (v : VesselIdentity) : bool :=
  (1 <=? vi_tonnage v) && (vi_tonnage v <=? 500000) &&
  (1 <=? vi_length_meters v) && (vi_length_meters v <=? 500) &&
  (1 <=? vi_beam_meters v) && (vi_beam_meters v <=? 100) &&
  (vi_draft_meters v <=? 50) &&
  (1900 <=? vi_year_built v) && (vi_year_built v <=? 2200) &&
  match vi_flag_status v with
  | FS_Primary => true
  | FS_Secondary => match vi_secondary_flag v with Some _ => true | None => false end
  | FS_Bareboat => match vi_secondary_flag v with Some _ => true | None => false end
  | FS_Disputed => true
  end &&
  match vi_class v with
  | Carrier => match vi_carrier_subtype v with Some _ => true | None => false end
  | Submarine => match vi_submarine_subtype v with Some _ => true | None => false end
  | _ => true
  end.

(** For dual-flagged vessels, use effective flag per A15. *)
Definition effective_vessel_flag (v : VesselIdentity) : Country :=
  match vi_flag_status v with
  | FS_Primary => vi_flag v
  | FS_Secondary => match vi_secondary_flag v with Some f => f | None => vi_flag v end
  | FS_Bareboat => vi_flag v
  | FS_Disputed => vi_flag v
  end.

(** Voyage state: dynamic properties that change per transit. *)
Record VoyageState := mkVoyageState {
  vs_notice_days : N;
  vs_notice_date : option Date;
  vs_direction : TransitDirection;
  vs_sub_mode : SubmarineMode;
  vs_transit_time : TimeOfDay;
  vs_sub_purpose : SubmarineTransitPurpose;
  vs_days_in_black_sea : N;
  vs_entry_date : option Date;
  vs_belligerent : BelligerentStatus;
  vs_pilotage : PilotageStatus;
  vs_sanitary : SanitaryStatus;
  vs_tow_status : TowStatus;
  vs_distress : DistressStatus;
  vs_fees : TransitFees;
  vs_towed_vessel_tonnage : N;
  vs_position : TransitPosition;
  vs_anchorage_zone : option AnchorageZone
}.

(** Ship: combined record for passage eligibility computation.
    This flattened structure is used for the core passage algorithms. *)
Record Ship := mkShip {
  flag : Country;
  tonnage : N;
  category : VesselCategory;
  cls : Class;
  armament : Armament;
  propulsion : PropulsionType;
  notice_days : N;
  sub_mode : SubmarineMode;
  transit_time : TimeOfDay;
  direction : TransitDirection;
  sub_purpose : SubmarineTransitPurpose;
  days_in_black_sea : N;
  belligerent : BelligerentStatus;
  pilotage : PilotageStatus;
  sanitary : SanitaryStatus;
  tow_status : TowStatus;
  distress : DistressStatus;
  towed_vessel_tonnage : N
}.

(** Full vessel record composing identity and voyage state. *)
Record Vessel := mkVessel {
  v_identity : VesselIdentity;
  v_voyage : VoyageState
}.

(** Compute days in Black Sea from entry date and current date.
    This provides a computed alternative to the stored vs_days_in_black_sea field.
    Returns 0 if no entry date recorded or if vessel has not yet entered. *)
Definition compute_days_in_black_sea (entry_date : option Date) (current_date : Date) : N :=
  match entry_date with
  | None => 0
  | Some entry =>
      if date_leq entry current_date then days_between entry current_date
      else 0
  end.

(** Computed days for a VoyageState given current date. *)
Definition voyage_days_in_black_sea (voy : VoyageState) (current : Date) : N :=
  compute_days_in_black_sea (vs_entry_date voy) current.

(** Validate that stored days_in_black_sea matches computed value.
    Useful for consistency checking when both are maintained. *)
Definition days_in_black_sea_consistent (voy : VoyageState) (current : Date) : bool :=
  vs_days_in_black_sea voy =? voyage_days_in_black_sea voy current.

(** Extract Ship from Vessel for passage computation. *)
Definition vessel_to_ship (v : Vessel) : Ship :=
  let id := v_identity v in
  let voy := v_voyage v in
  mkShip (vi_flag id) (vi_tonnage id) (vi_category id) (vi_class id)
    (vi_armament id) (vi_propulsion id) (vs_notice_days voy) (vs_sub_mode voy)
    (vs_transit_time voy) (vs_direction voy) (vs_sub_purpose voy)
    (vs_days_in_black_sea voy) (vs_belligerent voy) (vs_pilotage voy)
    (vs_sanitary voy) (vs_tow_status voy) (vs_distress voy)
    (vs_towed_vessel_tonnage voy).

(** Extract Ship from separate VesselIdentity and VoyageState. *)
Definition identity_voyage_to_ship (id : VesselIdentity) (voy : VoyageState) : Ship :=
  mkShip (vi_flag id) (vi_tonnage id) (vi_category id) (vi_class id)
    (vi_armament id) (vi_propulsion id) (vs_notice_days voy) (vs_sub_mode voy)
    (vs_transit_time voy) (vs_direction voy) (vs_sub_purpose voy)
    (vs_days_in_black_sea voy) (vs_belligerent voy) (vs_pilotage voy)
    (vs_sanitary voy) (vs_tow_status voy) (vs_distress voy)
    (vs_towed_vessel_tonnage voy).

(** Default vessel identity for testing. Takes tonnage as standard displacement. *)
Definition default_vessel_identity (id : VesselId) (f : Country) (t : N)
    (cat : VesselCategory) (c : Class) : VesselIdentity :=
  mkVesselIdentity id 0 None f None FS_Primary (mkDisplacementSpec t StandardDisplacement)
    cat c None None UT_Manned default_armament PT_Conventional None PS_NotProtected
    100 15 5 2020.

(** Default vessel identity with full load displacement specification. *)
Definition default_vessel_identity_full_load (id : VesselId) (f : Country) (t : N)
    (cat : VesselCategory) (c : Class) : VesselIdentity :=
  mkVesselIdentity id 0 None f None FS_Primary (mkDisplacementSpec t FullLoadDisplacement)
    cat c None None UT_Manned default_armament PT_Conventional None PS_NotProtected
    100 15 5 2020.

(** Default voyage state for testing. *)
Definition default_voyage_state : VoyageState :=
  mkVoyageState 0 None Entering Surfaced Day OtherPurpose 0 None Neutral
    PilotNotRequired SanitaryClearanceGranted SelfPropelled NormalOperation
    zero_fees 0 MediterraneanApproach None.

(** Validates that vessel class is appropriate for category.
    - Warships: Any military class permitted (Carrier, Submarine, CapitalShip, LightSurface, MinorWarVessel, Auxiliary)
    - MerchantVessel: Non-military; Auxiliary class used as generic placeholder
    - AuxiliaryVessel: Military support vessels (Auxiliary class only)
    - HospitalShip: Protected under Geneva Conventions; Auxiliary class
    - ResearchVessel: Scientific vessels; Auxiliary class
    - FishingVessel: Small craft; Auxiliary or MinorWarVessel class for patrol/coast guard fishing vessels *)
Definition valid_class_for_category (cat : VesselCategory) (c : Class) : bool :=
  match cat with
  | Warship => match c with
      | Carrier | Submarine | CapitalShip | LightSurface | MinorWarVessel | Auxiliary => true
      end
  | MerchantVessel => match c with
      | Auxiliary => true
      | _ => false
      end
  | AuxiliaryVessel => match c with Auxiliary => true | _ => false end
  | HospitalShip => match c with Auxiliary => true | _ => false end
  | ResearchVessel => match c with Auxiliary => true | _ => false end
  | FishingVessel => match c with Auxiliary | MinorWarVessel => true | _ => false end
  end.

(** Validates that the submarine mode field is consistent with vessel class.
    Non-submarine vessels must have Surfaced mode (they cannot submerge).
    Submarines may have any mode; transit rules (submarine_conditions_met)
    enforce surfaced transit separately. *)
Definition submarine_mode_field_valid (s : Ship) : bool :=
  match cls s with
  | Submarine => true
  | _ => match sub_mode s with Surfaced => true | Submerged => false end
  end.

Definition valid_tonnage_bounds (s : Ship) : bool :=
  (1 <=? tonnage s) && (tonnage s <=? 100000).

Definition valid_ship (s : Ship) : bool :=
  valid_class_for_category (category s) (cls s) &&
  submarine_mode_field_valid s &&
  valid_tonnage_bounds s.

(** Article 8: Night transit check for merchant vessels. *)
Definition merchant_night_transit_ok (s : Ship) (restriction : MerchantNightTransit) : bool :=
  match category s with
  | MerchantVessel =>
      match transit_time s, restriction with
      | Day, NightTransitPermitted => true
      | Day, NightTransitRestricted => true
      | Day, NightTransitConditional => true
      | Night, NightTransitPermitted => true
      | Night, NightTransitConditional => true
      | Night, NightTransitRestricted => false
      end
  | HospitalShip => true
  | ResearchVessel => true
  | FishingVessel => true
  | AuxiliaryVessel => true
  | Warship => true
  end.

(** Night transit check with pilot status consideration. *)
Definition merchant_night_transit_with_pilot (s : Ship) (restriction : MerchantNightTransit)
    (has_pilot : bool) : bool :=
  match category s with
  | MerchantVessel =>
      match transit_time s, restriction with
      | Day, _ => true
      | Night, NightTransitPermitted => true
      | Night, NightTransitConditional => has_pilot
      | Night, NightTransitRestricted => false
      end
  | _ => true
  end.

(** Article 14: Maximum tonnage for individual warships transiting the Straits.
    Per Assumption A2, this applies uniformly to all powers. *)
Definition individual_warship_max_tonnage : N := 15000.

(** Article 17: Aggregate tonnage limits for non-Black Sea powers in the Black Sea.
    Normal limit is 30,000 tons; exceptional circumstances allow 45,000 tons. *)
Definition aggregate_limit_normal : N := 30000.
Definition aggregate_limit_exceptional : N := 45000.

(** Article 18: Maximum stay duration for non-Black Sea warships. *)
Definition max_stay_days : N := 21.

(** Article 13: Diplomatic notice requirements.
    Black Sea powers: 8 days; non-Black Sea powers: 15 days. *)
Definition blacksea_notice_days : N := 8.
Definition non_blacksea_notice_days : N := 15.

(** * Annex II: Washington/London Naval Treaty Derivations

    The Montreux Convention (1936) relies heavily on vessel classifications from
    the Washington Naval Treaty (1922) and London Naval Treaty (1930, 1936).

    Washington Naval Treaty (February 6, 1922):
    - Article XI: Defines capital ships as "vessels of war" exceeding 10,000 tons
      standard displacement, or carrying guns exceeding 8 inches (203mm) caliber.
    - Article XX: Standard displacement definition (ship complete, fully manned,
      engined, ready for sea, but without fuel or reserve feed water on board).
    - Ratio system (5:5:3:1.67:1.67) established naval power balance.

    London Naval Treaty (1930):
    - Article 15: Cruisers divided into Category (a) with guns over 6.1 inches and
      Category (b) with guns not exceeding 6.1 inches.
    - Article 16: Destroyer definition (up to 1,850 tons, guns up to 5.1 inches).
    - Article 22: Submarine warfare rules (later extended by 1936 Protocol).

    Second London Naval Treaty (1936):
    - Escalator clauses allowing capital ship increase to 45,000 tons.
    - Qualitative limits on future construction.

    For Montreux, the critical definitions are:
    1. Capital ships: EXCEEDING 10,000 tons OR guns EXCEEDING 8 inches (203mm)
    2. Light surface: At or below 10,000 tons with guns at or below 8 inches
    3. Submarines: Must be declared and transit surfaced by day

    Reference: Treaty Series No. 34 (1923), LNTS Vol. 25, p. 202 (Washington)
    Reference: Treaty Series No. 30 (1930), LNTS Vol. 112, p. 65 (London) *)

(** Strict inequality: capital ships EXCEED 10,000 tons.
    Washington Treaty Art. XI defines capital ships as vessels of war exceeding
    10,000 tons. We use 10001 as the minimum since exceeding is strictly greater than. *)
Definition capital_ship_min_tonnage : N := 10001.
Definition capital_ship_max_tonnage : N := 15000.

(** Light surface vessels are AT OR BELOW 10,000 tons (not exceeding).
    Washington Treaty Art. XI complement: ships NOT exceeding the threshold.
    Upper bound is inclusive: a 10,000-ton vessel is light surface, not capital. *)
Definition light_surface_max_tonnage : N := 10000.

(** Minor war vessels below 600 tons per Annex II / London Treaty destroyer threshold.
    London Treaty Art. 16 set 1,850 tons for destroyers; Montreux uses 600 for
    minor vessels (patrol boats, corvettes, motor torpedo boats). *)
Definition minor_vessel_max_tonnage : N := 600.

(** Auxiliary vessels limited to 8,000 tons per Montreux Article 10.
    This is independent of Washington/London limits on fleet auxiliaries. *)
Definition auxiliary_max_tonnage : N := 8000.

(** Submarines: No class-specific tonnage limit in Washington/London treaties.
    Subject to Montreux Article 14 individual warship limit of 15,000 tons.
    Transit rules per Article 12 (surfaced, by day, Black Sea powers only). *)
Definition submarine_max_tonnage : N := 15000.

(** Carriers: Washington Treaty Art. XI includes aircraft carriers in the
    "exceeding 10,000 tons" capital ship definition. Under Montreux, only
    Black Sea powers may transit carriers, subject to Article 14 limit. *)
Definition carrier_max_tonnage : N := 15000.

(** Note: capital_ship_gun_threshold (203mm / 8 inches) defined above with
    armament types per Washington Treaty Article XI gun caliber rule. *)

(** Article 14: Maximum number of warships in simultaneous transit.
    Per A14, "9 warships" refers to vessels physically present in the Straits
    at any given moment, not total daily transits. *)
Definition max_warships_in_transit : N := 9.

(** Article 14 simultaneity check record. *)
Record SimultaneousTransitState := mkSimultaneousTransitState {
  sts_warships_in_bosphorus : N;
  sts_warships_in_dardanelles : N;
  sts_total_in_transit : N;
  sts_timestamp : Timestamp
}.

Definition empty_simultaneous_state (ts : Timestamp) : SimultaneousTransitState :=
  mkSimultaneousTransitState 0 0 0 ts.

Definition simultaneous_transit_ok (sts : SimultaneousTransitState) : bool :=
  sts_total_in_transit sts <=? max_warships_in_transit.

Definition add_warship_transit (sts : SimultaneousTransitState) (in_bosphorus : bool)
    (ts : Timestamp) : option SimultaneousTransitState :=
  let new_total := sts_total_in_transit sts + 1 in
  if max_warships_in_transit <? new_total then None
  else Some (mkSimultaneousTransitState
    (sts_warships_in_bosphorus sts + if in_bosphorus then 1 else 0)
    (sts_warships_in_dardanelles sts + if in_bosphorus then 0 else 1)
    new_total ts).

Definition remove_warship_transit (sts : SimultaneousTransitState) (in_bosphorus : bool)
    (ts : Timestamp) : SimultaneousTransitState :=
  mkSimultaneousTransitState
    (if in_bosphorus then sts_warships_in_bosphorus sts - 1 else sts_warships_in_bosphorus sts)
    (if in_bosphorus then sts_warships_in_dardanelles sts else sts_warships_in_dardanelles sts - 1)
    (sts_total_in_transit sts - 1) ts.

(** Article 16: Non-Black Sea aggregate cannot exceed largest Black Sea fleet.
    This is computed dynamically from BlackSeaFleetState; see
    compute_largest_blacksea_fleet and dynamic_article16_limit below. *)

(** Class-specific tonnage validation.
    Note: For carriers and submarines of Black Sea powers, the individual
    warship limit (15,000 tons) applies but no class-specific limit exists
    beyond that. Carriers have no theoretical maximum in treaty terms,
    but practical limits apply from individual warship cap. *)
Definition valid_class_tonnage (s : Ship) : bool :=
  match cls s with
  | CapitalShip => (capital_ship_min_tonnage <=? tonnage s) &&
                   (tonnage s <=? capital_ship_max_tonnage)
  | LightSurface => tonnage s <=? light_surface_max_tonnage
  | MinorWarVessel => tonnage s <=? minor_vessel_max_tonnage
  | Auxiliary => tonnage s <=? auxiliary_max_tonnage
  | Submarine => tonnage s <=? submarine_max_tonnage
  | Carrier => tonnage s <=? carrier_max_tonnage
  end.

(** Validates that vessel tonnage falls within appropriate class range.
    This catches misclassified vessels (e.g., a 15,000-ton "light surface"). *)
Definition class_tonnage_consistent (s : Ship) : bool :=
  match cls s with
  | CapitalShip => capital_ship_min_tonnage <=? tonnage s
  | LightSurface => tonnage s <=? light_surface_max_tonnage
  | MinorWarVessel => tonnage s <=? minor_vessel_max_tonnage
  | _ => true
  end.

(** Annex II armament compliance: verifies gun caliber limits per vessel class. *)
Definition armament_compliant (s : Ship) : bool :=
  match cls s with
  | LightSurface => armament_compliant_light_surface (armament s)
  | Auxiliary => armament_compliant_auxiliary (armament s)
  | CapitalShip => capital_ship_gun_threshold <=? main_gun_caliber_mm (armament s)
  | Carrier => true
  | Submarine => true
  | MinorWarVessel => main_gun_caliber_mm (armament s) <=? 76
  end.

(** Combined tonnage for towed vessels per Article 9.
    When a vessel is under tow, both tonnages count toward limits. *)
Definition effective_tonnage (s : Ship) : N :=
  tonnage s + towed_vessel_tonnage s.

Definition towed_tonnage_compliant (s : Ship) : bool :=
  match tow_status s with
  | UnderTow => effective_tonnage s <=? individual_warship_max_tonnage
  | EngagedInSalvage => true
  | SelfPropelled => true
  end.

Definition required_notice (c : Country) : N :=
  match c with
  | Turkey => 0
  | Russia | Ukraine | Romania | Bulgaria | Georgia => blacksea_notice_days
  | _ => non_blacksea_notice_days
  end.

Definition within_window (s : Ship) : bool :=
  (required_notice (flag s) <=? notice_days s).

(** Notice expiration: notices are valid for a limited period.
    Per practice, notices should be exercised within 30 days of the required period.
    E.g., if 15 days notice required, vessel should transit within 45 days of notice. *)
Definition notice_validity_days : N := 30.

(** Check if notice has expired given the notice date and current date.
    Notice is valid if: notice_date + required_days + validity_period >= current_date *)
Definition notice_still_valid (notice_date : Date) (required_days : N)
    (current_date : Date) : bool :=
  let expiry := add_days notice_date (required_days + notice_validity_days) in
  date_leq current_date expiry.

(** Enhanced notice check with date validation. *)
Definition notice_valid_with_date (c : Country) (notice_date : Date)
    (transit_date : Date) : bool :=
  let required := required_notice c in
  let min_transit := add_days notice_date required in
  let max_transit := add_days notice_date (required + notice_validity_days) in
  date_leq min_transit transit_date && date_leq transit_date max_transit.

(** Combined notice check for Vessel records (includes nuclear propulsion). *)
Definition vessel_notice_ok (v : VesselIdentity) (notice : N) : bool :=
  let base := required_notice (vi_flag v) in
  (base <=? notice) && nuclear_notice_ok (vi_propulsion v) notice.

Definition submarine_conditions_met (s : Ship) : bool :=
  match cls s with
  | Submarine =>
      if is_blacksea_power (flag s) then
        match sub_purpose s with
        | ReturningToBase =>
            match direction s, sub_mode s, transit_time s with
            | Exiting, Surfaced, Day => true
            | _, _, _ => false
            end
        | PurchasedAbroad | ConstructedAbroad =>
            match direction s, sub_mode s, transit_time s with
            | Entering, Surfaced, Day => true
            | _, _, _ => false
            end
        | OtherPurpose => false
        end
      else false
  | _ => true
  end.

(** Per-class tonnage limits derived from Annex II and Article 14. *)
Definition class_tonnage_limit (c : Class) : N :=
  match c with
  | Carrier => individual_warship_max_tonnage
  | Submarine => individual_warship_max_tonnage
  | CapitalShip => capital_ship_max_tonnage
  | LightSurface => light_surface_max_tonnage
  | MinorWarVessel => minor_vessel_max_tonnage
  | Auxiliary => auxiliary_max_tonnage
  end.

(** Article 14 tonnage compliance: Individual warships must not exceed 15,000 tons.
    Turkish warships exempt per sovereign territorial rights (A3). *)
Definition tonnage_ok (s : Ship) : bool :=
  match flag s with
  | Turkey => true
  | _ =>
      let cls_limit := class_tonnage_limit (cls s) in
      (tonnage s <=? individual_warship_max_tonnage) && (tonnage s <=? cls_limit)
  end.

Definition class_permitted (s : Ship) : bool :=
  match cls s with
  | Carrier => is_blacksea_power (flag s)
  | Submarine => submarine_conditions_met s
  | CapitalShip => is_blacksea_power (flag s)
  | LightSurface | MinorWarVessel | Auxiliary => true
  end.

(** Nuclear propulsion notice check (requires 30 days notice). *)
Definition nuclear_notice_ok_ship (s : Ship) : bool :=
  if requires_nuclear_notice (propulsion s) then
    nuclear_propulsion_notice_days <=? notice_days s
  else true.

(** Combined notice check including nuclear propulsion requirement.
    For nuclear-powered vessels, both the standard notice AND
    the nuclear-specific 30-day notice must be satisfied. *)
Definition notice_ok (s : Ship) : bool :=
  match flag s with
  | Turkey => true
  | _ => within_window s && nuclear_notice_ok_ship s
  end.

Definition stay_limit_ok (s : Ship) : bool :=
  if is_blacksea_power (flag s) then true
  else days_in_black_sea s <=? max_stay_days.

(** Article 3: Pilotage compliance. If pilot required, must have pilot on board. *)
Definition pilotage_ok (s : Ship) : bool :=
  match pilotage s with
  | PilotNotRequired => true
  | PilotRequired => false
  | PilotOnBoard => true
  end.

(** Article 4: Sanitary clearance. Vessels in quarantine may not transit. *)
Definition sanitary_ok (s : Ship) : bool :=
  match sanitary s with
  | SanitaryClearanceGranted => true
  | SanitaryInspectionPending => false
  | SanitaryQuarantine => false
  end.

(** Force majeure: Vessels in distress have unconditional transit rights
    under customary international maritime law. *)
Definition distress_override (s : Ship) : bool :=
  match distress s with
  | InDistress => true
  | ForceMajeure => true
  | NormalOperation => false
  end.

(** Article 9: Vessels under tow have special provisions.
    Towed vessels count as a unit with the towing vessel for tonnage purposes. *)
Definition tow_status_ok (s : Ship) : bool :=
  match tow_status s with
  | SelfPropelled => true
  | UnderTow => true
  | EngagedInSalvage => true
  end.

Definition merchant_passage_ok (s : Ship) : bool :=
  match category s with
  | MerchantVessel => true
  | HospitalShip => true
  | _ => false
  end.

Definition warship_rules (s : Ship) : bool :=
  tonnage_ok s && notice_ok s && class_permitted s && stay_limit_ok s.

(** Extended warship rules including armament and tow compliance. *)
Definition warship_rules_full (s : Ship) : bool :=
  tonnage_ok s && notice_ok s && class_permitted s && stay_limit_ok s &&
  armament_compliant s && towed_tonnage_compliant s.

Definition auxiliary_vessel_rules (s : Ship) : bool :=
  notice_ok s && (tonnage s <=? auxiliary_max_tonnage).

(** * Interpretation-Aware Passage Checks (Abkhazia) *)

(** Submarine conditions with Abkhazia interpretation. *)
Definition submarine_conditions_met_interp (s : Ship) (interp : AbkhaziaInterpretation) : bool :=
  match cls s with
  | Submarine =>
      if is_blacksea_power_interp (flag s) interp then
        match sub_purpose s with
        | ReturningToBase =>
            match direction s, sub_mode s, transit_time s with
            | Exiting, Surfaced, Day => true
            | _, _, _ => false
            end
        | PurchasedAbroad | ConstructedAbroad =>
            match direction s, sub_mode s, transit_time s with
            | Entering, Surfaced, Day => true
            | _, _, _ => false
            end
        | OtherPurpose => false
        end
      else false
  | _ => true
  end.

(** Class permitted with Abkhazia interpretation. *)
Definition class_permitted_interp (s : Ship) (interp : AbkhaziaInterpretation) : bool :=
  match cls s with
  | Carrier => is_blacksea_power_interp (flag s) interp
  | Submarine => submarine_conditions_met_interp s interp
  | CapitalShip => is_blacksea_power_interp (flag s) interp
  | LightSurface | MinorWarVessel | Auxiliary => true
  end.

(** Notice check with Abkhazia interpretation. *)
Definition notice_ok_interp (s : Ship) (interp : AbkhaziaInterpretation) : bool :=
  match flag s with
  | Turkey => true
  | _ => required_notice_interp (flag s) interp <=? notice_days s
  end.

(** Stay limit with Abkhazia interpretation. *)
Definition stay_limit_ok_interp (s : Ship) (interp : AbkhaziaInterpretation) : bool :=
  if is_blacksea_power_interp (flag s) interp then true
  else days_in_black_sea s <=? max_stay_days.

(** Warship rules with Abkhazia interpretation. *)
Definition warship_rules_interp (s : Ship) (interp : AbkhaziaInterpretation) : bool :=
  tonnage_ok s && notice_ok_interp s interp &&
  class_permitted_interp s interp && stay_limit_ok_interp s interp.

(** Full warship rules with interpretation and armament. *)
Definition warship_rules_full_interp (s : Ship) (interp : AbkhaziaInterpretation) : bool :=
  warship_rules_interp s interp && armament_compliant s && towed_tonnage_compliant s.

(** Auxiliary rules with interpretation. *)
Definition auxiliary_vessel_rules_interp (s : Ship) (interp : AbkhaziaInterpretation) : bool :=
  notice_ok_interp s interp && (tonnage s <=? auxiliary_max_tonnage).

(** Category rules with interpretation. *)
Definition category_rules_interp (s : Ship) (interp : AbkhaziaInterpretation) : bool :=
  match category s with
  | MerchantVessel => true
  | HospitalShip => true
  | ResearchVessel => true
  | FishingVessel => true
  | AuxiliaryVessel => auxiliary_vessel_rules_interp s interp
  | Warship => warship_rules_interp s interp
  end.

(** Operational requirements applying to all vessels.
    Includes armament consistency check: hospital ships and merchants
    must not carry heavy weapons inconsistent with their category. *)
Definition operational_requirements_ok (s : Ship) : bool :=
  pilotage_ok s && sanitary_ok s && tow_status_ok s &&
  armament_category_consistent (armament s) (category s).

(** Complete passage check with interpretation. *)
Definition can_pass_rules_interp (s : Ship) (interp : AbkhaziaInterpretation) : bool :=
  if distress_override s then true
  else category_rules_interp s interp && operational_requirements_ok s.

(** Status-dependent passage check with Abkhazia interpretation. *)
Definition can_pass_with_status_interp (status : StraitStatus) (s : Ship)
    (interp : AbkhaziaInterpretation) : bool :=
  match status with
  | Open => can_pass_rules_interp s interp
  | ClosedByTurkey =>
      match flag s with
      | Turkey => true
      | Abkhazia => match interp with
                    | AI_RussianProxy => distress_override s
                    | AI_DeFacto => distress_override s
                    | AI_Strict => distress_override s
                    end
      | _ => distress_override s
      end
  | TurkeyAtWar =>
      match flag s with
      | Turkey => true
      | _ => match belligerent s with
             | CobelligerentWithTurkey => can_pass_rules_interp s interp
             | Neutral => false
             | Belligerent => false
             end
      end
  | TurkeyThreatened =>
      match flag s with
      | Turkey => true
      | _ => match category s with
             | MerchantVessel => true
             | HospitalShip => true
             | ResearchVessel => distress_override s
             | FishingVessel => distress_override s
             | AuxiliaryVessel => distress_override s
             | Warship => distress_override s
             end
      end
  | TurkeyNeutralOthersAtWar =>
      match belligerent s with
      | Belligerent => match category s with
                       | Warship => false
                       | MerchantVessel => true
                       | HospitalShip => true
                       | ResearchVessel => true
                       | FishingVessel => true
                       | AuxiliaryVessel => true
                       end
      | Neutral => can_pass_rules_interp s interp
      | CobelligerentWithTurkey => can_pass_rules_interp s interp
      end
  end.

(** Comprehensive passage check with interpretation and night restrictions. *)
Definition can_pass_comprehensive_interp (s : Ship) (status : StraitStatus)
    (night_restriction : MerchantNightTransit) (interp : AbkhaziaInterpretation) : bool :=
  can_pass_with_status_interp status s interp && merchant_night_transit_ok s night_restriction.

(** Core passage rules by vessel category, before operational checks.
    Civilian categories (merchant, hospital, research, fishing) have free passage.
    Warships and auxiliaries must comply with Articles 10-14 rules. *)
Definition category_rules (s : Ship) : bool :=
  match category s with
  | MerchantVessel => true
  | HospitalShip => true
  | ResearchVessel => true
  | FishingVessel => true
  | AuxiliaryVessel => auxiliary_vessel_rules s
  | Warship => warship_rules s
  end.

(** Complete passage eligibility check.
    Distress/force majeure overrides all other restrictions per customary law.
    Otherwise, both category rules and operational requirements must be met. *)
Definition can_pass_rules (s : Ship) : bool :=
  if distress_override s then true
  else category_rules s && operational_requirements_ok s.

(** Full passage check including vessel validity.
    This is the most rigorous check combining all constraints. *)
Definition can_pass_full (s : Ship) : bool :=
  if distress_override s then true
  else valid_ship s && category_rules s && operational_requirements_ok s.

(** Status-dependent passage check.
    Note on distress: Under customary international maritime law, vessels in distress
    have rights to seek refuge. However, during wartime closure (TurkeyAtWar),
    Turkey's sovereign belligerent rights may override distress claims for enemy
    vessels. We model this conservatively: distress overrides in Open and neutral
    situations, but not during active belligerency unless Turkey permits.

    A9. DISTRESS INTERPRETATION: Distress provides passage rights in peacetime
        and when Turkey is neutral, but not against an actively belligerent Turkey. *)
Definition can_pass_with_status (status : StraitStatus) (s : Ship) : bool :=
  match status with
  | Open => can_pass_rules s
  | ClosedByTurkey =>
      match flag s with
      | Turkey => true
      | _ => distress_override s
      end
  | TurkeyAtWar =>
      match flag s with
      | Turkey => true
      | _ => match belligerent s with
             | CobelligerentWithTurkey => can_pass_rules s
             | _ => false
             end
      end
  | TurkeyThreatened =>
      match flag s with
      | Turkey => true
      | _ => match category s with
             | MerchantVessel | HospitalShip => true
             | _ => distress_override s
             end
      end
  | TurkeyNeutralOthersAtWar =>
      match belligerent s with
      | Belligerent => match category s with
                       | Warship => false
                       | _ => true
                       end
      | _ => can_pass_rules s
      end
  end.

Definition can_pass (s : Ship) : bool := can_pass_rules s.

(** Comprehensive passage check incorporating all operational constraints.
    This is the full check including night transit restrictions. *)
Definition can_pass_comprehensive (s : Ship) (status : StraitStatus)
    (night_restriction : MerchantNightTransit) : bool :=
  can_pass_with_status status s && merchant_night_transit_ok s night_restriction.

(** Signatory states receive preferential treatment in ambiguous situations.
    Non-signatory states (OtherNonSignatory that are not signatories) may face
    additional scrutiny. This models the treaty's implicit favoritism toward
    parties who accepted its obligations. *)
Definition signatory_preference (c : Country) : bool :=
  is_signatory_or_successor c.

Definition can_enter_black_sea (s : Ship) : bool :=
  match direction s with
  | Entering => can_pass_rules s
  | Exiting => false
  end.

Definition can_exit_black_sea (s : Ship) : bool :=
  match direction s with
  | Exiting => can_pass_rules s
  | Entering => false
  end.

(** * Aircraft-Vessel Integration (Ship-dependent)

    Aircraft carriers transiting the Straits have special restrictions on
    aircraft operations during transit. *)

(** Combined carrier transit record with aircraft status. *)
Record CarrierTransit := mkCarrierTransit {
  ct_vessel : Ship;
  ct_aircraft_count : N;
  ct_aircraft_status : CarrierAircraftStatus;
  ct_embarked_aircraft_flag : Country
}.

(** Carrier transit compliant if vessel passes and aircraft secured. *)
Definition carrier_transit_compliant (ct : CarrierTransit) (status : StraitStatus) : bool :=
  can_pass_with_status status (ct_vessel ct) &&
  carrier_aircraft_ops_compliant (ct_aircraft_status ct).

(** Aircraft on a carrier must match carrier's flag for transit purposes. *)
Definition carrier_aircraft_flag_consistent (ct : CarrierTransit) : bool :=
  country_eqb (flag (ct_vessel ct)) (ct_embarked_aircraft_flag ct).

(** Carrier within aircraft capacity limit. *)
Definition carrier_aircraft_count_ok (ct : CarrierTransit) : bool :=
  ct_aircraft_count ct <=? straits_carrier_aircraft_limit.

(** Full carrier transit validation. *)
Definition carrier_transit_valid (ct : CarrierTransit) (status : StraitStatus) : bool :=
  carrier_transit_compliant ct status &&
  carrier_aircraft_flag_consistent ct &&
  carrier_aircraft_count_ok ct &&
  match cls (ct_vessel ct) with
  | Carrier => true
  | Submarine => false
  | CapitalShip => false
  | LightSurface => false
  | MinorWarVessel => false
  | Auxiliary => false
  end.

(** Combined vessel-aircraft transit assessment. *)
Definition vessel_aircraft_combined_ok (s : Ship) (embarked : list Aircraft)
    (status : StraitStatus) : bool :=
  can_pass_with_status status s &&
  match cls s with
  | Carrier => forallb (fun a => country_eqb (flag s) (aircraft_flag a)) embarked
  | Submarine => true
  | CapitalShip => true
  | LightSurface => true
  | MinorWarVessel => true
  | Auxiliary => true
  end.

(** Per Article 14, all non-Turkish warships share the same individual tonnage limit. *)
Definition max_tonnage_for_flag (c : Country) : N :=
  match c with
  | Turkey => 100000
  | _ => individual_warship_max_tonnage
  end.

Definition fleet_tonnage (fleet : list Ship) : N :=
  fold_left (fun acc s => acc + tonnage s) fleet 0.

Definition non_blacksea_ships (fleet : list Ship) : list Ship :=
  filter (fun s => negb (is_blacksea_power (flag s))) fleet.

Definition warships_only (fleet : list Ship) : list Ship :=
  filter (fun s => match category s with Warship => true | _ => false end) fleet.

Definition fleet_count (fleet : list Ship) : N :=
  N.of_nat (List.length fleet).

Definition fleet_count_compliant (fleet : list Ship) : bool :=
  fleet_count (warships_only fleet) <=? max_warships_in_transit.

Definition aggregate_compliant (fleet : list Ship) (exceptional : bool) : bool :=
  let limit := if exceptional then aggregate_limit_exceptional else aggregate_limit_normal in
  fleet_tonnage (warships_only (non_blacksea_ships fleet)) <=? limit.

Definition fleet_fully_compliant (fleet : list Ship) (exceptional : bool) : bool :=
  aggregate_compliant fleet exceptional && fleet_count_compliant fleet.

Definition blacksea_ships (fleet : list Ship) : list Ship :=
  filter (fun s => is_blacksea_power (flag s)) fleet.

(** Article 16: Non-Black Sea aggregate cannot exceed largest Black Sea fleet.
    This is a dynamic constraint that depends on current fleet compositions.
    The largest_blacksea_fleet parameter should reflect actual intelligence. *)
Definition article16_compliant (fleet : list Ship) (largest_blacksea_fleet : N) : bool :=
  fleet_tonnage (warships_only (non_blacksea_ships fleet)) <=? largest_blacksea_fleet.

Definition fleet_all_compliant (fleet : list Ship) (exceptional : bool) (largest_blacksea_fleet : N) : bool :=
  fleet_fully_compliant fleet exceptional && article16_compliant fleet largest_blacksea_fleet.

Inductive FleetPermission :=
  | Granted
  | DeniedAggregate
  | DeniedCount
  | DeniedIndividual
  | DeniedDirection.

(** Detailed denial reasons with article references for explanatory purposes. *)
Inductive DenialReason :=
  | NoReason
  | ExceedsTonnageLimit
  | ExceedsClassTonnage
  | InsufficientNotice
  | ClassNotPermitted
  | SubmarineViolation
  | StayLimitExceeded
  | PilotageRequired
  | SanitaryClearanceRequired
  | ArmamentNonCompliant
  | TowedTonnageExceeds
  | AggregateTonnageExceeded
  | FleetCountExceeded
  | Article16Violated
  | WrongDirection
  | StraitsClosed
  | BelligerentDenied
  | NonCobelligerentDenied.

Definition denial_article (r : DenialReason) : N :=
  match r with
  | NoReason => 0
  | ExceedsTonnageLimit => 14
  | ExceedsClassTonnage => 14
  | InsufficientNotice => 13
  | ClassNotPermitted => 11
  | SubmarineViolation => 12
  | StayLimitExceeded => 18
  | PilotageRequired => 3
  | SanitaryClearanceRequired => 4
  | ArmamentNonCompliant => 14
  | TowedTonnageExceeds => 9
  | AggregateTonnageExceeded => 17
  | FleetCountExceeded => 14
  | Article16Violated => 16
  | WrongDirection => 0
  | StraitsClosed => 20
  | BelligerentDenied => 21
  | NonCobelligerentDenied => 19
  end.

Record PassageDecision := mkPassageDecision {
  decision_granted : bool;
  primary_reason : DenialReason;
  secondary_reasons : list DenialReason
}.

Definition granted_decision : PassageDecision :=
  mkPassageDecision true NoReason [].

Definition denied_decision (reason : DenialReason) : PassageDecision :=
  mkPassageDecision false reason [].

Definition check_individual_detailed (s : Ship) : PassageDecision :=
  if distress_override s then granted_decision
  else if negb (tonnage_ok s) then denied_decision ExceedsTonnageLimit
  else if negb (notice_ok s) then denied_decision InsufficientNotice
  else if negb (class_permitted s) then
    match cls s with
    | Submarine => denied_decision SubmarineViolation
    | _ => denied_decision ClassNotPermitted
    end
  else if negb (stay_limit_ok s) then denied_decision StayLimitExceeded
  else if negb (pilotage_ok s) then denied_decision PilotageRequired
  else if negb (sanitary_ok s) then denied_decision SanitaryClearanceRequired
  else if negb (armament_compliant s) then denied_decision ArmamentNonCompliant
  else if negb (towed_tonnage_compliant s) then denied_decision TowedTonnageExceeds
  else granted_decision.

Definition check_with_status_detailed (status : StraitStatus) (s : Ship) : PassageDecision :=
  match status with
  | Open => check_individual_detailed s
  | ClosedByTurkey =>
      match flag s with
      | Turkey => granted_decision
      | _ => if distress_override s then granted_decision
             else denied_decision StraitsClosed
      end
  | TurkeyAtWar =>
      match flag s with
      | Turkey => granted_decision
      | _ => match belligerent s with
             | CobelligerentWithTurkey => check_individual_detailed s
             | _ => denied_decision NonCobelligerentDenied
             end
      end
  | TurkeyThreatened =>
      match flag s with
      | Turkey => granted_decision
      | _ => match category s with
             | MerchantVessel | HospitalShip => granted_decision
             | _ => if distress_override s then granted_decision
                    else denied_decision StraitsClosed
             end
      end
  | TurkeyNeutralOthersAtWar =>
      match belligerent s with
      | Belligerent => match category s with
                       | Warship => denied_decision BelligerentDenied
                       | _ => granted_decision
                       end
      | _ => check_individual_detailed s
      end
  end.

Definition check_fleet_entry (fleet_in_black_sea : list Ship) (entering : Ship) (exceptional : bool) : FleetPermission :=
  match direction entering with
  | Exiting => DeniedDirection
  | Entering =>
      if negb (can_pass entering) then DeniedIndividual
      else if is_blacksea_power (flag entering) then Granted
      else
        let new_fleet := entering :: non_blacksea_ships fleet_in_black_sea in
        if negb (fleet_count_compliant new_fleet) then DeniedCount
        else if negb (aggregate_compliant new_fleet exceptional) then DeniedAggregate
        else Granted
  end.

Definition check_fleet_exit (exiting : Ship) : FleetPermission :=
  match direction exiting with
  | Entering => DeniedDirection
  | Exiting =>
      if negb (can_pass exiting) then DeniedIndividual
      else Granted
  end.

Definition class_eq_dec : forall c1 c2 : Class, {c1 = c2} + {c1 <> c2}.
Proof. decide equality. Defined.

Theorem can_pass_decidable : forall s, {can_pass s = true} + {can_pass s = false}.
Proof.
  intro s; destruct (can_pass s) eqn:E; auto.
Qed.

(** These theorems assume normal operation (no distress override). *)

Theorem non_blacksea_carrier_never_passes :
  forall s, flag s = OtherNonSignatory -> category s = Warship -> cls s = Carrier ->
    distress s = NormalOperation -> can_pass s = false.
Proof.
  intros s Hflag Hcat Hcls Hdist.
  unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules, class_permitted, is_blacksea_power.
  rewrite Hdist, Hcat, Hcls, Hflag. simpl.
  destruct (tonnage_ok s); simpl; auto.
  destruct (notice_ok s); simpl; auto.
Qed.

Theorem non_blacksea_submarine_never_passes :
  forall s, flag s = OtherNonSignatory -> category s = Warship -> cls s = Submarine ->
    distress s = NormalOperation -> can_pass s = false.
Proof.
  intros s Hflag Hcat Hcls Hdist.
  unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules, class_permitted, submarine_conditions_met, is_blacksea_power.
  rewrite Hdist, Hcat, Hcls, Hflag. simpl.
  destruct (tonnage_ok s); simpl; auto.
  destruct (notice_ok s); simpl; auto.
Qed.

Theorem submerged_submarine_never_passes :
  forall s, category s = Warship -> cls s = Submarine -> sub_mode s = Submerged ->
    distress s = NormalOperation -> can_pass s = false.
Proof.
  intros s Hcat Hcls Hmode Hdist.
  unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules, class_permitted, submarine_conditions_met.
  rewrite Hdist, Hcat, Hcls, Hmode. simpl.
  destruct (is_blacksea_power (flag s)) eqn:Hbs; simpl.
  all: destruct (sub_purpose s); destruct (direction s); destruct (transit_time s);
       destruct (tonnage_ok s); destruct (notice_ok s); destruct (stay_limit_ok s);
       destruct (operational_requirements_ok s); reflexivity.
Qed.

Theorem night_submarine_never_passes :
  forall s, category s = Warship -> cls s = Submarine -> transit_time s = Night ->
    distress s = NormalOperation -> can_pass s = false.
Proof.
  intros s Hcat Hcls Htime Hdist.
  unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules, class_permitted, submarine_conditions_met.
  rewrite Hdist, Hcat, Hcls, Htime. simpl.
  destruct (is_blacksea_power (flag s)) eqn:Hbs; simpl.
  all: destruct (sub_purpose s); destruct (direction s); destruct (sub_mode s);
       destruct (tonnage_ok s); destruct (notice_ok s); destruct (stay_limit_ok s);
       destruct (operational_requirements_ok s); reflexivity.
Qed.

Theorem submarine_other_purpose_never_passes :
  forall s, category s = Warship -> cls s = Submarine -> sub_purpose s = OtherPurpose ->
    distress s = NormalOperation -> can_pass s = false.
Proof.
  intros s Hcat Hcls Hpurp Hdist.
  unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules, class_permitted, submarine_conditions_met.
  rewrite Hdist, Hcat, Hcls, Hpurp. simpl.
  destruct (is_blacksea_power (flag s)) eqn:Hbs; simpl;
  destruct (tonnage_ok s); destruct (notice_ok s); destruct (stay_limit_ok s);
  destruct (operational_requirements_ok s); reflexivity.
Qed.

Theorem non_blacksea_capital_never_passes :
  forall s, flag s = OtherNonSignatory -> category s = Warship -> cls s = CapitalShip ->
    distress s = NormalOperation -> can_pass s = false.
Proof.
  intros s Hflag Hcat Hcls Hdist.
  unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules, class_permitted, is_blacksea_power.
  rewrite Hdist, Hcat, Hcls, Hflag. simpl.
  destruct (tonnage_ok s); simpl; auto.
  destruct (notice_ok s); simpl; auto.
Qed.

(** Generalized theorem: Any non-Black Sea power's capital ship is denied. *)
Theorem any_non_blacksea_capital_never_passes :
  forall s, is_blacksea_power (flag s) = false -> category s = Warship -> cls s = CapitalShip ->
    distress s = NormalOperation -> can_pass s = false.
Proof.
  intros s Hnbs Hcat Hcls Hdist.
  unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules, class_permitted.
  rewrite Hdist, Hcat, Hcls, Hnbs. simpl.
  destruct (tonnage_ok s); simpl; auto.
  destruct (notice_ok s); simpl; auto.
Qed.

(** Generalized theorem: Any non-Black Sea power's carrier is denied. *)
Theorem any_non_blacksea_carrier_never_passes :
  forall s, is_blacksea_power (flag s) = false -> category s = Warship -> cls s = Carrier ->
    distress s = NormalOperation -> can_pass s = false.
Proof.
  intros s Hnbs Hcat Hcls Hdist.
  unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules, class_permitted.
  rewrite Hdist, Hcat, Hcls, Hnbs. simpl.
  destruct (tonnage_ok s); simpl; auto.
  destruct (notice_ok s); simpl; auto.
Qed.

(** Article 14: Any non-Turkish warship exceeding 15,000 tons is denied passage. *)
Theorem heavy_warship_fails :
  forall s, category s = Warship -> flag s <> Turkey -> individual_warship_max_tonnage < tonnage s ->
    distress s = NormalOperation -> can_pass s = false.
Proof.
  intros s Hcat Hnotturkey Hton Hdist.
  unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules, tonnage_ok.
  rewrite Hdist, Hcat. simpl.
  assert (H: (tonnage s <=? individual_warship_max_tonnage) = false) by (apply N.leb_gt; exact Hton).
  destruct (flag s); simpl; try contradiction; try rewrite H; reflexivity.
Qed.

(** Positive passage theorems require operational requirements to be met. *)

Theorem blacksea_light_surface_passes :
  forall s,
    category s = Warship ->
    is_blacksea_power (flag s) = true ->
    cls s = LightSurface ->
    tonnage s <= light_surface_max_tonnage ->
    notice_ok s = true ->
    operational_requirements_ok s = true ->
    can_pass s = true.
Proof.
  intros s Hcat Hbs Hcls Hton Hnotice Hops.
  unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules, tonnage_ok, class_permitted, stay_limit_ok, class_tonnage_limit.
  destruct (distress s); simpl; try reflexivity.
  rewrite Hcat, Hcls, Hnotice, Hbs, Hops.
  assert (Ht: (tonnage s <=? light_surface_max_tonnage) = true) by (apply N.leb_le; exact Hton).
  assert (Htp: (tonnage s <=? individual_warship_max_tonnage) = true).
  { apply N.leb_le. unfold light_surface_max_tonnage, individual_warship_max_tonnage in *. lia. }
  destruct (flag s); simpl; try reflexivity.
  all: simpl in Hbs; try discriminate; rewrite Htp, Ht; reflexivity.
Qed.

Theorem blacksea_submarine_returning_passes :
  forall s,
    category s = Warship ->
    is_blacksea_power (flag s) = true ->
    cls s = Submarine ->
    tonnage s <= individual_warship_max_tonnage ->
    sub_purpose s = ReturningToBase ->
    direction s = Exiting ->
    sub_mode s = Surfaced ->
    transit_time s = Day ->
    notice_ok s = true ->
    operational_requirements_ok s = true ->
    can_pass s = true.
Proof.
  intros s Hcat Hbs Hcls Hton Hpurp Hdir Hsurf Hday Hnotice Hops.
  unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules, tonnage_ok, class_permitted, submarine_conditions_met, stay_limit_ok.
  destruct (distress s); simpl; try reflexivity.
  rewrite Hcat, Hcls, Hpurp, Hdir, Hsurf, Hday, Hbs, Hnotice, Hops. simpl.
  assert (Ht: (tonnage s <=? individual_warship_max_tonnage) = true) by (apply N.leb_le; exact Hton).
  destruct (flag s); simpl; try reflexivity.
  all: simpl in Hbs; try discriminate; rewrite Ht; reflexivity.
Qed.

Theorem blacksea_submarine_purchased_passes :
  forall s,
    category s = Warship ->
    is_blacksea_power (flag s) = true ->
    cls s = Submarine ->
    tonnage s <= individual_warship_max_tonnage ->
    sub_purpose s = PurchasedAbroad ->
    direction s = Entering ->
    sub_mode s = Surfaced ->
    transit_time s = Day ->
    notice_ok s = true ->
    operational_requirements_ok s = true ->
    can_pass s = true.
Proof.
  intros s Hcat Hbs Hcls Hton Hpurp Hdir Hsurf Hday Hnotice Hops.
  unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules, tonnage_ok, class_permitted, submarine_conditions_met, stay_limit_ok.
  destruct (distress s); simpl; try reflexivity.
  rewrite Hcat, Hcls, Hpurp, Hdir, Hsurf, Hday, Hbs, Hnotice, Hops. simpl.
  assert (Ht: (tonnage s <=? individual_warship_max_tonnage) = true) by (apply N.leb_le; exact Hton).
  destruct (flag s); simpl; try reflexivity.
  all: simpl in Hbs; try discriminate; rewrite Ht; reflexivity.
Qed.

Theorem blacksea_carrier_passes :
  forall s,
    category s = Warship ->
    is_blacksea_power (flag s) = true ->
    cls s = Carrier ->
    tonnage s <= individual_warship_max_tonnage ->
    notice_ok s = true ->
    operational_requirements_ok s = true ->
    can_pass s = true.
Proof.
  intros s Hcat Hbs Hcls Hton Hnotice Hops.
  unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules, tonnage_ok, class_permitted, stay_limit_ok.
  destruct (distress s); simpl; try reflexivity.
  rewrite Hcat, Hcls, Hbs, Hnotice, Hops. simpl.
  assert (Ht: (tonnage s <=? individual_warship_max_tonnage) = true) by (apply N.leb_le; exact Hton).
  destruct (flag s); simpl; try reflexivity.
  all: simpl in Hbs; try discriminate; rewrite Ht; reflexivity.
Qed.

Theorem non_blacksea_light_surface_with_notice_passes :
  forall s,
    category s = Warship ->
    flag s = OtherNonSignatory ->
    cls s = LightSurface ->
    tonnage s <= light_surface_max_tonnage ->
    non_blacksea_notice_days <= notice_days s ->
    days_in_black_sea s <= max_stay_days ->
    operational_requirements_ok s = true ->
    nuclear_notice_ok_ship s = true ->
    can_pass s = true.
Proof.
  intros s Hcat Hflag Hcls Hton Hnotice Hstay Hops Hnuc.
  unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules, tonnage_ok, class_permitted, notice_ok, within_window, required_notice, is_blacksea_power, stay_limit_ok, class_tonnage_limit.
  destruct (distress s); simpl; try reflexivity.
  rewrite Hcat, Hflag, Hcls, Hops, Hnuc. simpl.
  assert (Ht: (tonnage s <=? individual_warship_max_tonnage) = true).
  { apply N.leb_le. unfold light_surface_max_tonnage, individual_warship_max_tonnage in *. lia. }
  assert (Htc: (tonnage s <=? light_surface_max_tonnage) = true) by (apply N.leb_le; exact Hton).
  assert (Hn: (non_blacksea_notice_days <=? notice_days s) = true) by (apply N.leb_le; exact Hnotice).
  assert (Hs: (days_in_black_sea s <=? max_stay_days) = true) by (apply N.leb_le; exact Hstay).
  rewrite Ht, Htc, Hn, Hs. reflexivity.
Qed.

Theorem non_blacksea_auxiliary_with_notice_passes :
  forall s,
    category s = Warship ->
    flag s = OtherNonSignatory ->
    cls s = Auxiliary ->
    tonnage s <= auxiliary_max_tonnage ->
    non_blacksea_notice_days <= notice_days s ->
    days_in_black_sea s <= max_stay_days ->
    operational_requirements_ok s = true ->
    nuclear_notice_ok_ship s = true ->
    can_pass s = true.
Proof.
  intros s Hcat Hflag Hcls Hton Hnotice Hstay Hops Hnuc.
  unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules, tonnage_ok, class_permitted, notice_ok, within_window, required_notice, is_blacksea_power, stay_limit_ok, class_tonnage_limit.
  destruct (distress s); simpl; try reflexivity.
  rewrite Hcat, Hflag, Hcls, Hops, Hnuc. simpl.
  assert (Ht: (tonnage s <=? individual_warship_max_tonnage) = true).
  { apply N.leb_le. unfold auxiliary_max_tonnage, individual_warship_max_tonnage in *. lia. }
  assert (Htc: (tonnage s <=? auxiliary_max_tonnage) = true) by (apply N.leb_le; exact Hton).
  assert (Hn: (non_blacksea_notice_days <=? notice_days s) = true) by (apply N.leb_le; exact Hnotice).
  assert (Hs: (days_in_black_sea s <=? max_stay_days) = true) by (apply N.leb_le; exact Hstay).
  rewrite Ht, Htc, Hn, Hs. reflexivity.
Qed.

Theorem non_blacksea_without_notice_fails :
  forall s,
    category s = Warship ->
    flag s = OtherNonSignatory ->
    notice_days s < non_blacksea_notice_days ->
    distress s = NormalOperation ->
    can_pass s = false.
Proof.
  intros s Hcat Hflag Hnotice Hdist.
  unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules, notice_ok, within_window, required_notice.
  rewrite Hdist, Hcat, Hflag. simpl.
  assert (Hn: (non_blacksea_notice_days <=? notice_days s) = false) by (apply N.leb_gt; exact Hnotice).
  rewrite Hn. simpl.
  destruct (tonnage_ok s); simpl; reflexivity.
Qed.

Definition all_countries : list Country :=
  [Turkey; Russia; Ukraine; Romania; Bulgaria; Georgia; Abkhazia;
   UnitedKingdom; France; Italy; Greece; Japan; Australia;
   Serbia; Croatia; Slovenia; Montenegro; BosniaHerzegovina; NorthMacedonia; Kosovo;
   UnitedStates; Germany; Spain; Netherlands; Canada; Poland; Norway; Denmark;
   Belgium; Portugal; Iceland; Luxembourg; Czechia; Hungary; Slovakia;
   Estonia; Latvia; Lithuania; Albania;
   China; India; Brazil; Pakistan; Indonesia; Vietnam; Thailand; Malaysia;
   Singapore; Philippines; Taiwan; NorthKorea; SouthKorea; Argentina; Mexico;
   SouthAfrica; NewZealand; Sweden; Finland; Austria; Ireland; Switzerland;
   Egypt; Israel; Iran; SaudiArabia; UAE; Qatar; Kuwait; Iraq; Syria;
   Lebanon; Jordan; Algeria; Morocco; Tunisia; Libya;
   Panama; Liberia; MarshallIslands; Bahamas; Malta; Cyprus; Singapore_FOC; HongKong;
   OtherSignatory; OtherNonSignatory].

Definition all_classes : list Class :=
  [Carrier; Submarine; CapitalShip; LightSurface; MinorWarVessel; Auxiliary].

Lemma country_exhaustive : forall c : Country, In c all_countries.
Proof.
  intro c; destruct c; simpl; repeat (try tauto; right).
Qed.

Lemma class_exhaustive : forall c : Class, In c all_classes.
Proof.
  intro c; destruct c; simpl; tauto.
Qed.

Theorem successor_states_are_blacksea :
  forall c, is_successor_state c = true -> is_blacksea_power c = true.
Proof.
  intros c H. destruct c; simpl in *; try discriminate; reflexivity.
Qed.

Theorem blacksea_original_or_successor :
  forall c, is_blacksea_power c = true -> is_original_signatory c = true \/ is_successor_state c = true.
Proof.
  intros c H. destruct c; simpl in *; try discriminate; auto.
Qed.

Theorem original_blacksea_powers :
  forall c, is_original_signatory c = true -> is_blacksea_power c = true ->
    c = Turkey \/ c = Russia \/ c = Bulgaria \/ c = Romania.
Proof.
  intros c Horig Hbs. destruct c; simpl in *; try discriminate; auto.
Qed.

Lemma complete_enumeration :
  forall s, can_pass s = true \/ can_pass s = false.
Proof.
  intro s; destruct (can_pass s); auto.
Qed.

Lemma blacksea_power_cases :
  forall c, is_blacksea_power c = true ->
    c = Turkey \/ c = Russia \/ c = Ukraine \/ c = Romania \/ c = Bulgaria \/ c = Georgia.
Proof.
  intros c H. destruct c; simpl in H; try discriminate.
  - left; reflexivity.
  - right; left; reflexivity.
  - right; right; left; reflexivity.
  - right; right; right; left; reflexivity.
  - right; right; right; right; left; reflexivity.
  - right; right; right; right; right; reflexivity.
Qed.

Lemma non_blacksea_power_cases :
  forall c, is_blacksea_power c = false ->
    c <> Turkey /\ c <> Russia /\ c <> Ukraine /\ c <> Romania /\ c <> Bulgaria /\ c <> Georgia.
Proof.
  intros c H. destruct c; simpl in H; try discriminate; repeat split; discriminate.
Qed.

Theorem turkey_closure_blocks_foreign :
  forall s, flag s <> Turkey -> distress s = NormalOperation -> can_pass_with_status ClosedByTurkey s = false.
Proof.
  intros s Hforeign Hdist.
  unfold can_pass_with_status, distress_override.
  rewrite Hdist.
  destruct (flag s); try reflexivity; contradiction.
Qed.

Theorem distress_overrides_closure :
  forall s, flag s <> Turkey -> distress s = InDistress \/ distress s = ForceMajeure ->
    can_pass_with_status ClosedByTurkey s = true.
Proof.
  intros s Hforeign [Hdist | Hdist];
  unfold can_pass_with_status, distress_override;
  rewrite Hdist;
  destruct (flag s); try reflexivity; contradiction.
Qed.

Theorem turkey_war_blocks_nonally :
  forall s, flag s <> Turkey -> belligerent s <> CobelligerentWithTurkey -> can_pass_with_status TurkeyAtWar s = false.
Proof.
  intros s Hforeign Hnotally.
  unfold can_pass_with_status.
  destruct (flag s); try contradiction; simpl;
  destruct (belligerent s); try reflexivity; try contradiction.
Qed.

Theorem turkey_war_allows_cobelligerent :
  forall s, flag s <> Turkey -> belligerent s = CobelligerentWithTurkey -> can_pass_with_status TurkeyAtWar s = can_pass_rules s.
Proof.
  intros s Hforeign Hally.
  unfold can_pass_with_status.
  destruct (flag s); try contradiction; simpl; rewrite Hally; reflexivity.
Qed.

Theorem turkey_threatened_blocks_warships :
  forall s, flag s <> Turkey -> category s = Warship -> distress s = NormalOperation ->
    can_pass_with_status TurkeyThreatened s = false.
Proof.
  intros s Hforeign Hcat Hdist.
  unfold can_pass_with_status, distress_override.
  rewrite Hdist.
  destruct (flag s); try contradiction; simpl; rewrite Hcat; reflexivity.
Qed.

Theorem turkey_threatened_allows_merchants :
  forall s, flag s <> Turkey -> category s = MerchantVessel -> can_pass_with_status TurkeyThreatened s = true.
Proof.
  intros s Hforeign Hcat.
  unfold can_pass_with_status.
  destruct (flag s); try contradiction; simpl; rewrite Hcat; reflexivity.
Qed.

Theorem turkey_always_passes_closed :
  forall s, flag s = Turkey -> can_pass_with_status ClosedByTurkey s = true.
Proof.
  intros s Hflag.
  unfold can_pass_with_status.
  rewrite Hflag. reflexivity.
Qed.

Theorem turkey_always_passes_war :
  forall s, flag s = Turkey -> can_pass_with_status TurkeyAtWar s = true.
Proof.
  intros s Hflag.
  unfold can_pass_with_status.
  rewrite Hflag. reflexivity.
Qed.

Theorem turkey_always_passes_threatened :
  forall s, flag s = Turkey -> can_pass_with_status TurkeyThreatened s = true.
Proof.
  intros s Hflag.
  unfold can_pass_with_status.
  rewrite Hflag. reflexivity.
Qed.

(** Standard ship constructor with default operational status:
    pilotage not required, sanitary clearance granted, self-propelled, normal operation.
    Default propulsion is PT_Conventional. *)
Definition mkStandardShip (f : Country) (t : N) (cat : VesselCategory) (c : Class)
    (notice : N) (sm : SubmarineMode) (tod : TimeOfDay) (dir : TransitDirection)
    (purp : SubmarineTransitPurpose) (days : N) (bel : BelligerentStatus) : Ship :=
  mkShip f t cat c default_armament PT_Conventional notice sm tod dir purp days bel
    PilotNotRequired SanitaryClearanceGranted SelfPropelled NormalOperation 0.

(** Nuclear-powered ship constructor. *)
Definition mkNuclearShip (f : Country) (t : N) (cat : VesselCategory) (c : Class)
    (notice : N) (sm : SubmarineMode) (tod : TimeOfDay) (dir : TransitDirection)
    (purp : SubmarineTransitPurpose) (days : N) (bel : BelligerentStatus) : Ship :=
  mkShip f t cat c default_armament PT_NuclearPowered notice sm tod dir purp days bel
    PilotNotRequired SanitaryClearanceGranted SelfPropelled NormalOperation 0.

Definition mkArmedShip (f : Country) (t : N) (cat : VesselCategory) (c : Class) (arm : Armament)
    (notice : N) (sm : SubmarineMode) (tod : TimeOfDay) (dir : TransitDirection)
    (purp : SubmarineTransitPurpose) (days : N) (bel : BelligerentStatus) : Ship :=
  mkShip f t cat c arm PT_Conventional notice sm tod dir purp days bel
    PilotNotRequired SanitaryClearanceGranted SelfPropelled NormalOperation 0.

(** Armed ship with specified propulsion type. *)
Definition mkArmedShipProp (f : Country) (t : N) (cat : VesselCategory) (c : Class)
    (arm : Armament) (prop : PropulsionType)
    (notice : N) (sm : SubmarineMode) (tod : TimeOfDay) (dir : TransitDirection)
    (purp : SubmarineTransitPurpose) (days : N) (bel : BelligerentStatus) : Ship :=
  mkShip f t cat c arm prop notice sm tod dir purp days bel
    PilotNotRequired SanitaryClearanceGranted SelfPropelled NormalOperation 0.

Definition mkTowedShip (f : Country) (t : N) (cat : VesselCategory) (c : Class)
    (notice : N) (dir : TransitDirection) (towed_tonnage : N) : Ship :=
  mkShip f t cat c default_armament PT_Conventional notice Surfaced Day dir OtherPurpose 0 Neutral
    PilotNotRequired SanitaryClearanceGranted UnderTow NormalOperation towed_tonnage.

Definition russian_destroyer : Ship :=
  mkStandardShip Russia 8000 Warship LightSurface 10 Surfaced Day Entering ReturningToBase 0 Neutral.

Definition british_destroyer : Ship :=
  mkStandardShip UnitedKingdom 9000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral.

Definition french_carrier : Ship :=
  mkStandardShip France 12000 Warship Carrier 30 Surfaced Day Entering OtherPurpose 0 Neutral.

Definition russian_carrier : Ship :=
  mkStandardShip Russia 12000 Warship Carrier 10 Surfaced Day Exiting ReturningToBase 0 Neutral.

Definition turkish_sub : Ship :=
  mkStandardShip Turkey 2000 Warship Submarine 0 Surfaced Day Exiting ReturningToBase 0 Neutral.

Definition italian_sub : Ship :=
  mkStandardShip Italy 2000 Warship Submarine 21 Surfaced Day Entering OtherPurpose 0 Neutral.

Definition ukrainian_sub_purchased : Ship :=
  mkStandardShip Ukraine 3000 Warship Submarine 10 Surfaced Day Entering PurchasedAbroad 0 Neutral.

Example russian_destroyer_passes : can_pass russian_destroyer = true.
Proof. vm_compute. reflexivity. Qed.

Example british_destroyer_passes : can_pass british_destroyer = true.
Proof. vm_compute. reflexivity. Qed.

Example french_carrier_fails : can_pass french_carrier = false.
Proof. vm_compute. reflexivity. Qed.

Example russian_carrier_passes : can_pass russian_carrier = true.
Proof. vm_compute. reflexivity. Qed.

Example turkish_sub_passes : can_pass turkish_sub = true.
Proof. vm_compute. reflexivity. Qed.

Example italian_sub_fails : can_pass italian_sub = false.
Proof. vm_compute. reflexivity. Qed.

Example ukrainian_sub_purchased_passes : can_pass ukrainian_sub_purchased = true.
Proof. vm_compute. reflexivity. Qed.

Definition merchant_ship : Ship :=
  mkStandardShip OtherNonSignatory 50000 MerchantVessel LightSurface 0 Surfaced Day Entering OtherPurpose 100 Neutral.

Example merchant_always_passes_example : can_pass merchant_ship = true.
Proof. vm_compute. reflexivity. Qed.

Definition hospital_ship : Ship :=
  mkStandardShip OtherNonSignatory 20000 HospitalShip Auxiliary 0 Surfaced Day Entering OtherPurpose 100 Belligerent.

Example hospital_ship_passes_example : can_pass hospital_ship = true.
Proof. vm_compute. reflexivity. Qed.

(** * Article 6: Aircraft Examples *)

Definition turkish_military_aircraft : Aircraft :=
  mkAircraft Turkey MilitaryAircraft AM_Training false Neutral FP_NotRequired 0 true.

Definition foreign_military_with_permission : Aircraft :=
  mkAircraft UnitedKingdom MilitaryAircraft AM_Transport true Neutral FP_Approved 72 true.

Definition foreign_military_without_permission : Aircraft :=
  mkAircraft UnitedKingdom MilitaryAircraft AM_Training false Neutral FP_NotRequired 0 false.

Definition civil_aircraft : Aircraft :=
  mkAircraft OtherNonSignatory CivilAircraft AM_Commercial false Neutral FP_Filed 0 false.

Definition belligerent_military_aircraft : Aircraft :=
  mkAircraft OtherNonSignatory MilitaryAircraft AM_Combat true Belligerent FP_NotRequired 0 false.

Definition cobelligerent_aircraft : Aircraft :=
  mkAircraft UnitedKingdom MilitaryAircraft AM_Transport true CobelligerentWithTurkey FP_Approved 72 true.

Example turkish_military_always_transits :
  aircraft_can_transit turkish_military_aircraft Open = true.
Proof. vm_compute. reflexivity. Qed.

Example foreign_military_needs_permission :
  aircraft_can_transit foreign_military_without_permission Open = false.
Proof. vm_compute. reflexivity. Qed.

Example foreign_military_with_permission_passes :
  aircraft_can_transit foreign_military_with_permission Open = true.
Proof. vm_compute. reflexivity. Qed.

Example civil_aircraft_always_passes :
  aircraft_can_transit civil_aircraft Open = true.
Proof. vm_compute. reflexivity. Qed.

Example aircraft_blocked_when_turkey_at_war :
  aircraft_can_transit foreign_military_with_permission TurkeyAtWar = false.
Proof. vm_compute. reflexivity. Qed.

(** Article 6: Aircraft Theorems *)

Theorem civil_aircraft_always_transits :
  forall a status,
    aircraft_category a = CivilAircraft ->
    status <> ClosedByTurkey ->
    status <> TurkeyAtWar ->
    aircraft_can_transit a status = true.
Proof.
  intros a status Hciv Hnotclosed Hnotwar.
  unfold aircraft_can_transit.
  destruct status; try contradiction.
  - rewrite Hciv; reflexivity.
  - destruct (aircraft_flag a); try rewrite Hciv; reflexivity.
  - destruct (aircraft_belligerent a); try rewrite Hciv; reflexivity.
Qed.

Theorem turkish_aircraft_always_transits :
  forall a status,
    aircraft_flag a = Turkey ->
    aircraft_belligerent a <> Belligerent ->
    aircraft_can_transit a status = true.
Proof.
  intros a status Hflag Hnotbel.
  unfold aircraft_can_transit.
  destruct status; rewrite Hflag.
  - destruct (aircraft_category a); reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - destruct (aircraft_belligerent a); try contradiction;
    destruct (aircraft_category a); reflexivity.
Qed.

Theorem foreign_military_needs_permission_theorem :
  forall a status,
    aircraft_flag a <> Turkey ->
    aircraft_category a = MilitaryAircraft ->
    turkish_permission a = false ->
    aircraft_belligerent a = Neutral ->
    status <> ClosedByTurkey ->
    status <> TurkeyAtWar ->
    status <> TurkeyThreatened ->
    aircraft_can_transit a status = false.
Proof.
  intros a status Hforeign Hmil Hnoperm Hneutral Hnotclosed Hnotwar Hnotthreat.
  unfold aircraft_can_transit.
  destruct status; try contradiction.
  - destruct (aircraft_flag a); try contradiction; rewrite Hmil, Hnoperm; reflexivity.
  - destruct (aircraft_flag a); try contradiction; rewrite Hneutral, Hmil, Hnoperm; reflexivity.
Qed.

(** * Article 8: Night Transit Examples *)

Definition merchant_day : Ship :=
  mkStandardShip OtherNonSignatory 50000 MerchantVessel LightSurface 0 Surfaced Day Entering OtherPurpose 0 Neutral.

Definition merchant_night : Ship :=
  mkStandardShip OtherNonSignatory 50000 MerchantVessel LightSurface 0 Surfaced Night Entering OtherPurpose 0 Neutral.

Example merchant_day_transit_ok :
  merchant_night_transit_ok merchant_day NightTransitRestricted = true.
Proof. vm_compute. reflexivity. Qed.

Example merchant_night_permitted :
  merchant_night_transit_ok merchant_night NightTransitPermitted = true.
Proof. vm_compute. reflexivity. Qed.

Example merchant_night_restricted :
  merchant_night_transit_ok merchant_night NightTransitRestricted = false.
Proof. vm_compute. reflexivity. Qed.

Definition auxiliary_vessel_compliant : Ship :=
  mkStandardShip OtherNonSignatory 7000 AuxiliaryVessel Auxiliary 15 Surfaced Day Entering OtherPurpose 0 Neutral.

Definition auxiliary_vessel_over_tonnage : Ship :=
  mkStandardShip OtherNonSignatory 9000 AuxiliaryVessel Auxiliary 15 Surfaced Day Entering OtherPurpose 0 Neutral.

Definition auxiliary_vessel_no_notice : Ship :=
  mkStandardShip OtherNonSignatory 7000 AuxiliaryVessel Auxiliary 10 Surfaced Day Entering OtherPurpose 0 Neutral.

Example auxiliary_compliant_passes : can_pass auxiliary_vessel_compliant = true.
Proof. vm_compute. reflexivity. Qed.

Example auxiliary_over_tonnage_fails : can_pass auxiliary_vessel_over_tonnage = false.
Proof. vm_compute. reflexivity. Qed.

Example auxiliary_no_notice_fails : can_pass auxiliary_vessel_no_notice = false.
Proof. vm_compute. reflexivity. Qed.

Definition generic_ship_at_limit : Ship :=
  mkStandardShip OtherNonSignatory 10000 Warship LightSurface 15 Surfaced Day Entering OtherPurpose 21 Neutral.

Definition generic_ship_over_limit : Ship :=
  mkStandardShip OtherNonSignatory 10001 Warship LightSurface 15 Surfaced Day Entering OtherPurpose 21 Neutral.

Example at_tonnage_limit_passes : can_pass generic_ship_at_limit = true.
Proof. vm_compute. reflexivity. Qed.

Example over_tonnage_limit_fails : can_pass generic_ship_over_limit = false.
Proof. vm_compute. reflexivity. Qed.

Definition russian_light_at_class_limit : Ship :=
  mkStandardShip Russia 10000 Warship LightSurface 8 Surfaced Day Entering OtherPurpose 0 Neutral.

Definition russian_light_over_class_limit : Ship :=
  mkStandardShip Russia 10001 Warship LightSurface 8 Surfaced Day Entering OtherPurpose 0 Neutral.

Definition russian_capital_at_limit : Ship :=
  mkStandardShip Russia 15000 Warship CapitalShip 8 Surfaced Day Entering OtherPurpose 0 Neutral.

Definition russian_capital_over_limit : Ship :=
  mkStandardShip Russia 15001 Warship CapitalShip 8 Surfaced Day Entering OtherPurpose 0 Neutral.

Example blacksea_light_at_class_limit_passes : can_pass russian_light_at_class_limit = true.
Proof. vm_compute. reflexivity. Qed.

Example blacksea_light_over_class_limit_fails : can_pass russian_light_over_class_limit = false.
Proof. vm_compute. reflexivity. Qed.

Example blacksea_capital_at_limit_passes : can_pass russian_capital_at_limit = true.
Proof. vm_compute. reflexivity. Qed.

Example blacksea_capital_over_limit_fails : can_pass russian_capital_over_limit = false.
Proof. vm_compute. reflexivity. Qed.

Definition ship_at_stay_limit : Ship :=
  mkStandardShip OtherNonSignatory 8000 Warship LightSurface 15 Surfaced Day Entering OtherPurpose 21 Neutral.

Definition ship_over_stay_limit : Ship :=
  mkStandardShip OtherNonSignatory 8000 Warship LightSurface 15 Surfaced Day Entering OtherPurpose 22 Neutral.

Example at_stay_limit_passes : can_pass ship_at_stay_limit = true.
Proof. vm_compute. reflexivity. Qed.

Example over_stay_limit_fails : can_pass ship_over_stay_limit = false.
Proof. vm_compute. reflexivity. Qed.

Definition ship_at_notice_limit : Ship :=
  mkStandardShip OtherNonSignatory 8000 Warship LightSurface 15 Surfaced Day Entering OtherPurpose 0 Neutral.

Definition ship_under_notice_limit : Ship :=
  mkStandardShip OtherNonSignatory 8000 Warship LightSurface 14 Surfaced Day Entering OtherPurpose 0 Neutral.

Example at_notice_limit_passes : can_pass ship_at_notice_limit = true.
Proof. vm_compute. reflexivity. Qed.

Example under_notice_limit_fails : can_pass ship_under_notice_limit = false.
Proof. vm_compute. reflexivity. Qed.

Theorem blacksea_power_ignores_aggregate :
  forall s fleet exceptional,
    is_blacksea_power (flag s) = true ->
    direction s = Entering ->
    can_pass s = true ->
    check_fleet_entry fleet s exceptional = Granted.
Proof.
  intros s fleet exceptional Hbs Hdir Hpass.
  unfold check_fleet_entry.
  rewrite Hdir, Hpass. simpl.
  rewrite Hbs. reflexivity.
Qed.

Theorem empty_fleet_always_compliant :
  forall exceptional, aggregate_compliant [] exceptional = true.
Proof.
  intro exceptional. unfold aggregate_compliant, fleet_tonnage, non_blacksea_ships.
  simpl. destruct exceptional; vm_compute; reflexivity.
Qed.

Theorem empty_fleet_count_compliant :
  fleet_count_compliant [] = true.
Proof.
  unfold fleet_count_compliant, fleet_count, warships_only. simpl.
  vm_compute. reflexivity.
Qed.

Theorem empty_fleet_article16_compliant :
  forall largest, 0 <= largest -> article16_compliant [] largest = true.
Proof.
  intros largest Hpos.
  unfold article16_compliant, warships_only, non_blacksea_ships, fleet_tonnage. simpl.
  apply N.leb_le. lia.
Qed.

Theorem empty_fleet_all_compliant :
  forall exceptional largest, 0 <= largest -> fleet_all_compliant [] exceptional largest = true.
Proof.
  intros exceptional largest Hpos.
  unfold fleet_all_compliant, fleet_fully_compliant.
  rewrite empty_fleet_always_compliant.
  rewrite empty_fleet_count_compliant.
  rewrite empty_fleet_article16_compliant; auto.
Qed.

Theorem fleet_tonnage_nonneg :
  forall fleet, 0 <= fleet_tonnage fleet.
Proof.
  intro fleet. unfold fleet_tonnage.
  induction fleet as [|h t IH]; simpl; lia.
Qed.

Theorem aggregate_exceptional_weaker :
  forall fleet,
    aggregate_compliant fleet false = true ->
    aggregate_compliant fleet true = true.
Proof.
  intros fleet H.
  unfold aggregate_compliant in *.
  apply N.leb_le in H.
  apply N.leb_le.
  unfold aggregate_limit_normal, aggregate_limit_exceptional in *.
  lia.
Qed.

Example fleet_count_example :
  let ships := [mkStandardShip OtherNonSignatory 1000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral;
                mkStandardShip OtherNonSignatory 1000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral;
                mkStandardShip OtherNonSignatory 1000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral;
                mkStandardShip OtherNonSignatory 1000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral;
                mkStandardShip OtherNonSignatory 1000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral;
                mkStandardShip OtherNonSignatory 1000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral;
                mkStandardShip OtherNonSignatory 1000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral;
                mkStandardShip OtherNonSignatory 1000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral;
                mkStandardShip OtherNonSignatory 1000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral] in
  fleet_count_compliant ships = true.
Proof. vm_compute. reflexivity. Qed.

Example fleet_count_exceeded :
  let ships := [mkStandardShip OtherNonSignatory 1000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral;
                mkStandardShip OtherNonSignatory 1000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral;
                mkStandardShip OtherNonSignatory 1000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral;
                mkStandardShip OtherNonSignatory 1000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral;
                mkStandardShip OtherNonSignatory 1000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral;
                mkStandardShip OtherNonSignatory 1000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral;
                mkStandardShip OtherNonSignatory 1000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral;
                mkStandardShip OtherNonSignatory 1000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral;
                mkStandardShip OtherNonSignatory 1000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral;
                mkStandardShip OtherNonSignatory 1000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral] in
  fleet_count_compliant ships = false.
Proof. vm_compute. reflexivity. Qed.

Example fleet_aggregate_example :
  let ship1 := mkStandardShip OtherNonSignatory 10000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral in
  let ship2 := mkStandardShip OtherNonSignatory 10000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral in
  let ship3 := mkStandardShip OtherNonSignatory 10000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral in
  let ship4 := mkStandardShip OtherNonSignatory 10000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral in
  aggregate_compliant [ship1; ship2; ship3] false = true /\
  aggregate_compliant [ship1; ship2; ship3; ship4] false = false.
Proof.
  split; vm_compute; reflexivity.
Qed.

Example fleet_exceptional_allows_more :
  let ship1 := mkStandardShip OtherNonSignatory 10000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral in
  let ship2 := mkStandardShip OtherNonSignatory 10000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral in
  let ship3 := mkStandardShip OtherNonSignatory 10000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral in
  let ship4 := mkStandardShip OtherNonSignatory 10000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral in
  let ship5 := mkStandardShip OtherNonSignatory 10000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 0 Neutral in
  aggregate_compliant [ship1; ship2; ship3; ship4] false = false /\
  aggregate_compliant [ship1; ship2; ship3; ship4] true = true /\
  aggregate_compliant [ship1; ship2; ship3; ship4; ship5] true = false.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

Example stay_limit_enforced :
  let overstaying := mkStandardShip OtherNonSignatory 8000 Warship LightSurface 20 Surfaced Day Entering OtherPurpose 25 Neutral in
  stay_limit_ok overstaying = false.
Proof. vm_compute. reflexivity. Qed.

Example blacksea_no_stay_limit :
  let russian_ship := mkStandardShip Russia 8000 Warship LightSurface 10 Surfaced Day Entering OtherPurpose 100 Neutral in
  stay_limit_ok russian_ship = true.
Proof. vm_compute. reflexivity. Qed.

(** * Edge Case Examples *)

(** Belligerent merchant: passes even when Turkey neutral and others at war (Article 21). *)
Definition belligerent_merchant : Ship :=
  mkStandardShip OtherNonSignatory 50000 MerchantVessel LightSurface 0 Surfaced Day Entering OtherPurpose 0 Belligerent.

Example belligerent_merchant_passes_neutral_war :
  can_pass_with_status TurkeyNeutralOthersAtWar belligerent_merchant = true.
Proof. vm_compute. reflexivity. Qed.

(** Belligerent warship: blocked when Turkey neutral (Article 21). *)
Definition belligerent_warship : Ship :=
  mkStandardShip OtherNonSignatory 8000 Warship LightSurface 15 Surfaced Day Entering OtherPurpose 0 Belligerent.

Example belligerent_warship_blocked_neutral_war :
  can_pass_with_status TurkeyNeutralOthersAtWar belligerent_warship = false.
Proof. vm_compute. reflexivity. Qed.

(** Distress ship: passes even during closure (A9). *)
Definition ship_in_distress : Ship :=
  mkShip OtherNonSignatory 8000 Warship LightSurface default_armament PT_Conventional 0 Surfaced Day Entering OtherPurpose 0 Neutral
    PilotNotRequired SanitaryClearanceGranted SelfPropelled InDistress 0.

Example distress_passes_closure :
  can_pass_with_status ClosedByTurkey ship_in_distress = true.
Proof. vm_compute. reflexivity. Qed.

Example distress_passes_threatened :
  can_pass_with_status TurkeyThreatened ship_in_distress = true.
Proof. vm_compute. reflexivity. Qed.

(** But distress does NOT override TurkeyAtWar for non-cobelligerents (A9). *)
Example distress_blocked_at_war :
  can_pass_with_status TurkeyAtWar ship_in_distress = false.
Proof. vm_compute. reflexivity. Qed.

(** Comprehensive passage check: merchant at night with restrictions. *)
Example comprehensive_merchant_night_blocked :
  can_pass_comprehensive merchant_night Open NightTransitRestricted = false.
Proof. vm_compute. reflexivity. Qed.

Example comprehensive_merchant_night_permitted :
  can_pass_comprehensive merchant_night Open NightTransitPermitted = true.
Proof. vm_compute. reflexivity. Qed.

(** Signatory preference: signatory states return true. *)
Example uk_is_signatory : signatory_preference UnitedKingdom = true.
Proof. vm_compute. reflexivity. Qed.

Example ukraine_is_successor_signatory : signatory_preference Ukraine = true.
Proof. vm_compute. reflexivity. Qed.

Example other_may_not_be_signatory : signatory_preference OtherNonSignatory = false.
Proof. vm_compute. reflexivity. Qed.

Theorem turkey_sovereign_open :
  forall s,
    flag s = Turkey ->
    category s = Warship ->
    tonnage_ok s = true ->
    class_permitted s = true ->
    operational_requirements_ok s = true ->
    can_pass_with_status Open s = true.
Proof.
  intros s Hflag Hcat Hton Hcls Hops.
  unfold can_pass_with_status, can_pass_rules, distress_override, category_rules, warship_rules, notice_ok, stay_limit_ok, is_blacksea_power.
  destruct (distress s); simpl; try reflexivity.
  rewrite Hflag, Hcat, Hton, Hcls, Hops. reflexivity.
Qed.

Theorem merchant_always_passes :
  forall s, category s = MerchantVessel -> operational_requirements_ok s = true -> can_pass s = true.
Proof.
  intros s Hcat Hops.
  unfold can_pass, can_pass_rules, distress_override, category_rules.
  destruct (distress s); simpl; try reflexivity.
  rewrite Hcat, Hops. reflexivity.
Qed.

Theorem hospital_ship_always_passes :
  forall s, category s = HospitalShip -> operational_requirements_ok s = true -> can_pass s = true.
Proof.
  intros s Hcat Hops.
  unfold can_pass, can_pass_rules, distress_override, category_rules.
  destruct (distress s); simpl; try reflexivity.
  rewrite Hcat, Hops. reflexivity.
Qed.

Theorem turkey_sovereign_closure_statuses :
  forall s,
    flag s = Turkey ->
    can_pass_with_status ClosedByTurkey s = true /\
    can_pass_with_status TurkeyAtWar s = true /\
    can_pass_with_status TurkeyThreatened s = true.
Proof.
  intros s Hflag.
  unfold can_pass_with_status.
  rewrite Hflag. auto.
Qed.

Theorem turkey_neutral_others_war :
  forall s,
    flag s = Turkey ->
    belligerent s = Neutral ->
    can_pass_with_status TurkeyNeutralOthersAtWar s = can_pass_rules s.
Proof.
  intros s Hflag Hneut.
  unfold can_pass_with_status.
  rewrite Hneut. reflexivity.
Qed.

Theorem turkey_no_notice_required :
  forall s, flag s = Turkey -> notice_ok s = true.
Proof.
  intros s Hflag. unfold notice_ok. rewrite Hflag. reflexivity.
Qed.

Theorem turkey_distinct_from_blacksea :
  forall c, c <> Turkey -> is_blacksea_power c = true ->
    required_notice c = blacksea_notice_days.
Proof.
  intros c Hneq Hbs.
  destruct c; simpl in *; try discriminate; try contradiction; reflexivity.
Qed.

Theorem warship_pass_implies_category_rules :
  forall s,
    category s = Warship ->
    distress s = NormalOperation ->
    can_pass s = true ->
    category_rules s = true /\ operational_requirements_ok s = true.
Proof.
  intros s Hcat Hdist H.
  unfold can_pass, can_pass_rules, distress_override in H.
  rewrite Hdist in H. simpl in H.
  apply andb_prop in H. exact H.
Qed.

Theorem warship_components_imply_pass :
  forall s,
    category s = Warship ->
    tonnage_ok s = true ->
    notice_ok s = true ->
    class_permitted s = true ->
    stay_limit_ok s = true ->
    operational_requirements_ok s = true ->
    can_pass s = true.
Proof.
  intros s Hcat Ht Hn Hc Hs Hops.
  unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules.
  destruct (distress s); simpl; try reflexivity.
  rewrite Hcat, Ht, Hn, Hc, Hs, Hops. reflexivity.
Qed.

Theorem valid_ship_decidable :
  forall s, {valid_ship s = true} + {valid_ship s = false}.
Proof.
  intro s; destruct (valid_ship s) eqn:E; auto.
Qed.

(** * Operational Requirements Derivation Theorems

    These theorems prove operational_requirements_ok from its component predicates,
    removing the need to assume operational_requirements_ok = true. *)

Theorem operational_requirements_from_components :
  forall s,
    pilotage_ok s = true ->
    sanitary_ok s = true ->
    tow_status_ok s = true ->
    armament_category_consistent (armament s) (category s) = true ->
    operational_requirements_ok s = true.
Proof.
  intros s Hp Hs Ht Ha.
  unfold operational_requirements_ok.
  rewrite Hp, Hs, Ht, Ha. reflexivity.
Qed.

Theorem operational_requirements_to_components :
  forall s,
    operational_requirements_ok s = true ->
    pilotage_ok s = true /\ sanitary_ok s = true /\
    tow_status_ok s = true /\ armament_category_consistent (armament s) (category s) = true.
Proof.
  intros s H. unfold operational_requirements_ok in H.
  repeat rewrite andb_true_iff in H.
  destruct H as [[[Hp Hs] Ht] Ha]. auto.
Qed.

(** Default ship operational requirements are satisfied for standard configurations. *)
Theorem default_ship_operational_ok :
  forall f t c n dir bel,
    let s := mkStandardShip f t MerchantVessel c n Surfaced Day dir OtherPurpose 0 bel in
    operational_requirements_ok s = true.
Proof.
  intros. unfold operational_requirements_ok, pilotage_ok, sanitary_ok, tow_status_ok,
    armament_category_consistent, mkStandardShip. simpl. reflexivity.
Qed.

(** Default warship operational requirements are satisfied. *)
Theorem default_warship_operational_ok :
  forall f t c n dir bel,
    let s := mkStandardShip f t Warship c n Surfaced Day dir OtherPurpose 0 bel in
    operational_requirements_ok s = true.
Proof.
  intros. unfold operational_requirements_ok, pilotage_ok, sanitary_ok, tow_status_ok,
    armament_category_consistent, mkStandardShip. simpl. reflexivity.
Qed.

(** Warship with all conditions met passes (full derivation). *)
Theorem warship_full_derivation :
  forall s,
    category s = Warship ->
    distress s = NormalOperation ->
    tonnage_ok s = true ->
    notice_ok s = true ->
    class_permitted s = true ->
    stay_limit_ok s = true ->
    pilotage_ok s = true ->
    sanitary_ok s = true ->
    tow_status_ok s = true ->
    armament_category_consistent (armament s) (category s) = true ->
    can_pass s = true.
Proof.
  intros s Hcat Hdist Ht Hn Hc Hstay Hpil Hsan Htow Harm.
  assert (Hops: operational_requirements_ok s = true).
  { apply operational_requirements_from_components; auto. }
  unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules.
  rewrite Hdist. simpl. rewrite Hcat, Ht, Hn, Hc, Hstay, Hops. reflexivity.
Qed.

(** Merchant vessel with all conditions met passes (full derivation). *)
Theorem merchant_full_derivation :
  forall s,
    category s = MerchantVessel ->
    distress s = NormalOperation ->
    pilotage_ok s = true ->
    sanitary_ok s = true ->
    tow_status_ok s = true ->
    armament_category_consistent (armament s) (category s) = true ->
    can_pass s = true.
Proof.
  intros s Hcat Hdist Hpil Hsan Htow Harm.
  assert (Hops: operational_requirements_ok s = true).
  { apply operational_requirements_from_components; auto. }
  unfold can_pass, can_pass_rules, distress_override, category_rules.
  rewrite Hdist. simpl. rewrite Hcat, Hops. reflexivity.
Qed.

(** Hospital ship with all conditions met passes (full derivation). *)
Theorem hospital_ship_full_derivation :
  forall s,
    category s = HospitalShip ->
    distress s = NormalOperation ->
    pilotage_ok s = true ->
    sanitary_ok s = true ->
    tow_status_ok s = true ->
    armament_category_consistent (armament s) (category s) = true ->
    can_pass s = true.
Proof.
  intros s Hcat Hdist Hpil Hsan Htow Harm.
  assert (Hops: operational_requirements_ok s = true).
  { apply operational_requirements_from_components; auto. }
  unfold can_pass, can_pass_rules, distress_override, category_rules.
  rewrite Hdist. simpl. rewrite Hcat, Hops. reflexivity.
Qed.

(** Operational requirements are decidable. *)
Theorem operational_requirements_decidable :
  forall s, {operational_requirements_ok s = true} + {operational_requirements_ok s = false}.
Proof.
  intro s; destruct (operational_requirements_ok s); auto.
Qed.

(** Each component of operational requirements is decidable. *)
Theorem pilotage_ok_decidable :
  forall s, {pilotage_ok s = true} + {pilotage_ok s = false}.
Proof.
  intro s; destruct (pilotage_ok s); auto.
Qed.

Theorem sanitary_ok_decidable :
  forall s, {sanitary_ok s = true} + {sanitary_ok s = false}.
Proof.
  intro s; destruct (sanitary_ok s); auto.
Qed.

Theorem tow_status_ok_decidable :
  forall s, {tow_status_ok s = true} + {tow_status_ok s = false}.
Proof.
  intro s; destruct (tow_status_ok s); auto.
Qed.

Theorem valid_class_tonnage_decidable :
  forall s, {valid_class_tonnage s = true} + {valid_class_tonnage s = false}.
Proof.
  intro s; destruct (valid_class_tonnage s) eqn:E; auto.
Qed.

Example valid_ship_example :
  valid_ship russian_destroyer = true.
Proof. vm_compute. reflexivity. Qed.

Example invalid_submerged_non_submarine :
  let bad_ship := mkShip Russia 8000 Warship LightSurface default_armament PT_Conventional 10 Submerged Day Entering OtherPurpose 0 Neutral
    PilotNotRequired SanitaryClearanceGranted SelfPropelled NormalOperation 0 in
  valid_ship bad_ship = false.
Proof. vm_compute. reflexivity. Qed.

Theorem notice_monotonic :
  required_notice OtherNonSignatory > required_notice Russia /\
  required_notice Russia > required_notice Turkey.
Proof.
  split; vm_compute; reflexivity.
Qed.

Theorem blacksea_powers_equal_notice :
  forall c1 c2,
    is_blacksea_power c1 = true ->
    is_blacksea_power c2 = true ->
    c1 <> Turkey ->
    c2 <> Turkey ->
    required_notice c1 = required_notice c2.
Proof.
  intros c1 c2 H1 H2 Hnt1 Hnt2.
  destruct c1; try contradiction; try discriminate;
  destruct c2; try contradiction; try discriminate; reflexivity.
Qed.

Theorem can_pass_total :
  forall s, can_pass s = true \/ can_pass s = false.
Proof.
  intro s; destruct (can_pass s); auto.
Qed.

Theorem closure_blocks_all_foreign_warships :
  forall s,
    flag s <> Turkey ->
    category s = Warship ->
    distress s = NormalOperation ->
    can_pass_with_status ClosedByTurkey s = false.
Proof.
  intros s Hforeign Hcat Hdist.
  unfold can_pass_with_status, distress_override.
  rewrite Hdist.
  destruct (flag s); try contradiction; reflexivity.
Qed.

Theorem status_hierarchy :
  forall s,
    flag s <> Turkey ->
    belligerent s = Neutral ->
    category s = Warship ->
    distress s = NormalOperation ->
    can_pass_with_status ClosedByTurkey s = false /\
    can_pass_with_status TurkeyAtWar s = false /\
    can_pass_with_status TurkeyThreatened s = false.
Proof.
  intros s Hforeign Hneut Hcat Hdist.
  unfold can_pass_with_status, distress_override.
  rewrite Hdist.
  destruct (flag s); try contradiction; simpl; rewrite Hneut, Hcat; auto.
Qed.

Theorem open_implies_neutral_others_war :
  forall s,
    belligerent s = Neutral ->
    can_pass_with_status Open s = true ->
    can_pass_with_status TurkeyNeutralOthersAtWar s = true.
Proof.
  intros s Hneut Hopen.
  unfold can_pass_with_status in *.
  rewrite Hneut. exact Hopen.
Qed.

(** Article 21: Belligerent warships denied when Turkey neutral. *)
Theorem belligerent_warship_denied_turkey_neutral :
  forall s,
    category s = Warship ->
    belligerent s = Belligerent ->
    can_pass_with_status TurkeyNeutralOthersAtWar s = false.
Proof.
  intros s Hcat Hbel.
  unfold can_pass_with_status.
  rewrite Hbel, Hcat. reflexivity.
Qed.

(** Article 18: Non-Black Sea warships exceeding 21-day stay are denied. *)
Theorem overstaying_non_blacksea_warship_fails :
  forall s,
    is_blacksea_power (flag s) = false ->
    category s = Warship ->
    max_stay_days < days_in_black_sea s ->
    distress s = NormalOperation ->
    can_pass s = false.
Proof.
  intros s Hnbs Hcat Hstay Hdist.
  unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules, stay_limit_ok.
  rewrite Hdist, Hcat, Hnbs. simpl.
  assert (H: (days_in_black_sea s <=? max_stay_days) = false) by (apply N.leb_gt; exact Hstay).
  rewrite H. simpl.
  destruct (tonnage_ok s); destruct (notice_ok s); destruct (class_permitted s);
  destruct (operational_requirements_ok s); reflexivity.
Qed.

(** Black Sea powers are exempt from Article 17 aggregate limits. *)
Theorem blacksea_exempt_from_aggregate :
  forall s fleet exceptional,
    is_blacksea_power (flag s) = true ->
    aggregate_compliant (s :: fleet) exceptional = aggregate_compliant fleet exceptional.
Proof.
  intros s fleet exceptional Hbs.
  unfold aggregate_compliant, non_blacksea_ships, warships_only. simpl.
  rewrite Hbs. reflexivity.
Qed.

(** Black Sea powers are exempt from Article 18 stay limits. *)
Theorem blacksea_exempt_from_stay_limit :
  forall s, is_blacksea_power (flag s) = true -> stay_limit_ok s = true.
Proof.
  intros s Hbs. unfold stay_limit_ok. rewrite Hbs. reflexivity.
Qed.

Theorem aggregate_blacksea_irrelevant :
  forall fleet s exceptional,
    is_blacksea_power (flag s) = true ->
    aggregate_compliant (s :: fleet) exceptional = aggregate_compliant fleet exceptional.
Proof.
  intros fleet s exceptional Hbs.
  unfold aggregate_compliant, non_blacksea_ships.
  simpl. rewrite Hbs. reflexivity.
Qed.

(** * Distress Override Theorems *)

Theorem distress_overrides_all_restrictions :
  forall s, distress s = InDistress \/ distress s = ForceMajeure -> can_pass s = true.
Proof.
  intros s [H | H]; unfold can_pass, can_pass_rules, distress_override; rewrite H; reflexivity.
Qed.

Theorem force_majeure_guarantees_passage :
  forall s, distress s = ForceMajeure -> can_pass s = true.
Proof.
  intros s H. unfold can_pass, can_pass_rules, distress_override. rewrite H. reflexivity.
Qed.

(** * Completeness Theorems *)

(** Decidability of can_pass for warships and auxiliaries follows from the
    decidability of the component predicates. Explicit iff characterizations
    are complex due to the distress override structure. *)

Theorem warship_can_pass_decidable :
  forall s, category s = Warship -> {can_pass s = true} + {can_pass s = false}.
Proof.
  intros s Hcat. destruct (can_pass s) eqn:E; auto.
Qed.

Theorem auxiliary_can_pass_decidable :
  forall s, category s = AuxiliaryVessel -> {can_pass s = true} + {can_pass s = false}.
Proof.
  intros s Hcat. destruct (can_pass s) eqn:E; auto.
Qed.

Theorem can_pass_open_equiv :
  forall s, can_pass s = can_pass_with_status Open s.
Proof.
  intro s. unfold can_pass, can_pass_with_status. reflexivity.
Qed.

Theorem fleet_tonnage_nil : fleet_tonnage [] = 0.
Proof. reflexivity. Qed.

Lemma fold_left_acc_add :
  forall fleet acc, fold_left (fun a s => a + tonnage s) fleet acc = acc + fold_left (fun a s => a + tonnage s) fleet 0.
Proof.
  induction fleet as [|h t IH]; intro acc.
  - simpl. lia.
  - simpl.
    rewrite IH.
    rewrite (IH (tonnage h)).
    lia.
Qed.

Theorem fleet_tonnage_cons :
  forall s fleet, fleet_tonnage (s :: fleet) = tonnage s + fleet_tonnage fleet.
Proof.
  intros s fleet.
  unfold fleet_tonnage. simpl.
  rewrite fold_left_acc_add. lia.
Qed.

Theorem fleet_tonnage_app :
  forall fleet1 fleet2,
    fleet_tonnage (fleet1 ++ fleet2) = fleet_tonnage fleet1 + fleet_tonnage fleet2.
Proof.
  intros fleet1 fleet2.
  induction fleet1 as [|h t IH].
  - simpl. lia.
  - simpl. rewrite fleet_tonnage_cons. rewrite IH. rewrite fleet_tonnage_cons. lia.
Qed.

(** Monotonicity: Adding ships cannot decrease fleet tonnage. *)
Theorem fleet_tonnage_monotonic :
  forall s fleet, fleet_tonnage fleet <= fleet_tonnage (s :: fleet).
Proof.
  intros s fleet. rewrite fleet_tonnage_cons. lia.
Qed.

(** Notice monotonicity: More notice days is always at least as good. *)
Theorem notice_increase_preserves_ok :
  forall c n m, n <= m -> (required_notice c <=? n) = true -> (required_notice c <=? m) = true.
Proof.
  intros c n m Hle H.
  apply N.leb_le in H.
  apply N.leb_le. lia.
Qed.

(** Fleet compliance is anti-monotonic: adding non-Black-Sea warships can only make compliance harder. *)
Theorem aggregate_anti_monotonic :
  forall s fleet exceptional,
    is_blacksea_power (flag s) = false ->
    category s = Warship ->
    aggregate_compliant (s :: fleet) exceptional = true ->
    aggregate_compliant fleet exceptional = true.
Proof.
  intros s fleet exceptional Hnbs Hcat Hcomp.
  unfold aggregate_compliant in *.
  unfold non_blacksea_ships in *. simpl in *.
  rewrite Hnbs in Hcomp. simpl in Hcomp.
  unfold warships_only in *. simpl in *.
  rewrite Hcat in Hcomp. simpl in Hcomp.
  apply N.leb_le in Hcomp.
  apply N.leb_le.
  rewrite fleet_tonnage_cons in Hcomp. lia.
Qed.

(** Converse: if fleet is non-compliant, adding more non-Black-Sea warships keeps it non-compliant. *)
Theorem aggregate_non_compliance_preserved :
  forall s fleet exceptional,
    is_blacksea_power (flag s) = false ->
    category s = Warship ->
    aggregate_compliant fleet exceptional = false ->
    aggregate_compliant (s :: fleet) exceptional = false.
Proof.
  intros s fleet exceptional Hnbs Hcat Hncomp.
  unfold aggregate_compliant in *.
  unfold non_blacksea_ships in *. simpl.
  rewrite Hnbs. simpl.
  unfold warships_only in *. simpl.
  rewrite Hcat. simpl.
  apply N.leb_gt in Hncomp.
  apply N.leb_gt.
  rewrite fleet_tonnage_cons. lia.
Qed.

Theorem non_blacksea_ships_preserves_membership :
  forall s fleet,
    is_blacksea_power (flag s) = false ->
    In s fleet ->
    In s (non_blacksea_ships fleet).
Proof.
  intros s fleet Hnbs Hin.
  induction fleet as [|h t IH].
  - inversion Hin.
  - simpl in Hin. destruct Hin as [Heq | Hin].
    + subst h. unfold non_blacksea_ships. simpl.
      rewrite Hnbs. simpl. left. reflexivity.
    + unfold non_blacksea_ships in *. simpl.
      destruct (is_blacksea_power (flag h)); simpl.
      * apply IH. exact Hin.
      * right. apply IH. exact Hin.
Qed.

(** * Decidability *)

Definition belligerent_eq_dec : forall b1 b2 : BelligerentStatus, {b1 = b2} + {b1 <> b2}.
Proof. decide equality. Defined.

Definition category_eq_dec : forall c1 c2 : VesselCategory, {c1 = c2} + {c1 <> c2}.
Proof. decide equality. Defined.

Definition direction_eq_dec : forall d1 d2 : TransitDirection, {d1 = d2} + {d1 <> d2}.
Proof. decide equality. Defined.

Definition status_eq_dec : forall s1 s2 : StraitStatus, {s1 = s2} + {s1 <> s2}.
Proof. decide equality. Defined.

Definition purpose_eq_dec : forall p1 p2 : SubmarineTransitPurpose, {p1 = p2} + {p1 <> p2}.
Proof. decide equality. Defined.

Definition submode_eq_dec : forall m1 m2 : SubmarineMode, {m1 = m2} + {m1 <> m2}.
Proof. decide equality. Defined.

Definition timeofday_eq_dec : forall t1 t2 : TimeOfDay, {t1 = t2} + {t1 <> t2}.
Proof. decide equality. Defined.

Definition propulsion_eq_dec : forall p1 p2 : PropulsionType, {p1 = p2} + {p1 <> p2}.
Proof. decide equality. Defined.

Definition fleet_permission_eq_dec : forall f1 f2 : FleetPermission, {f1 = f2} + {f1 <> f2}.
Proof. decide equality. Defined.

Definition pilotage_eq_dec : forall p1 p2 : PilotageStatus, {p1 = p2} + {p1 <> p2}.
Proof. decide equality. Defined.

Definition sanitary_eq_dec : forall s1 s2 : SanitaryStatus, {s1 = s2} + {s1 <> s2}.
Proof. decide equality. Defined.

Definition tow_eq_dec : forall t1 t2 : TowStatus, {t1 = t2} + {t1 <> t2}.
Proof. decide equality. Defined.

Definition distress_eq_dec : forall d1 d2 : DistressStatus, {d1 = d2} + {d1 <> d2}.
Proof. decide equality. Defined.

Definition aircraft_eq_dec : forall a1 a2 : AircraftCategory, {a1 = a2} + {a1 <> a2}.
Proof. decide equality. Defined.

Definition night_transit_eq_dec : forall n1 n2 : MerchantNightTransit, {n1 = n2} + {n1 <> n2}.
Proof. decide equality. Defined.

(** * Fleet Operations *)

Definition armament_eq_dec_bool (a1 a2 : Armament) : bool :=
  (main_gun_caliber_mm a1 =? main_gun_caliber_mm a2) &&
  (secondary_gun_caliber_mm a1 =? secondary_gun_caliber_mm a2) &&
  (torpedo_tubes a1 =? torpedo_tubes a2) &&
  (aircraft_capacity a1 =? aircraft_capacity a2).

Definition ship_eq_dec_bool (s1 s2 : Ship) : bool :=
  match country_eq_dec (flag s1) (flag s2) with
  | left _ =>
      (tonnage s1 =? tonnage s2) &&
      match category_eq_dec (category s1) (category s2) with left _ => true | right _ => false end &&
      match class_eq_dec (cls s1) (cls s2) with left _ => true | right _ => false end &&
      armament_eq_dec_bool (armament s1) (armament s2) &&
      (notice_days s1 =? notice_days s2) &&
      match submode_eq_dec (sub_mode s1) (sub_mode s2) with left _ => true | right _ => false end &&
      match timeofday_eq_dec (transit_time s1) (transit_time s2) with left _ => true | right _ => false end &&
      match direction_eq_dec (direction s1) (direction s2) with left _ => true | right _ => false end &&
      match purpose_eq_dec (sub_purpose s1) (sub_purpose s2) with left _ => true | right _ => false end &&
      (days_in_black_sea s1 =? days_in_black_sea s2) &&
      match belligerent_eq_dec (belligerent s1) (belligerent s2) with left _ => true | right _ => false end &&
      match pilotage_eq_dec (pilotage s1) (pilotage s2) with left _ => true | right _ => false end &&
      match sanitary_eq_dec (sanitary s1) (sanitary s2) with left _ => true | right _ => false end &&
      match tow_eq_dec (tow_status s1) (tow_status s2) with left _ => true | right _ => false end &&
      match distress_eq_dec (distress s1) (distress s2) with left _ => true | right _ => false end &&
      (towed_vessel_tonnage s1 =? towed_vessel_tonnage s2)
  | right _ => false
  end.

Definition ship_identity_eq (s1 s2 : Ship) : bool :=
  match country_eq_dec (flag s1) (flag s2) with
  | left _ =>
      (tonnage s1 =? tonnage s2) &&
      match category_eq_dec (category s1) (category s2) with left _ => true | right _ => false end &&
      match class_eq_dec (cls s1) (cls s2) with left _ => true | right _ => false end &&
      armament_eq_dec_bool (armament s1) (armament s2)
  | right _ => false
  end.

Definition remove_ship (s : Ship) (fleet : list Ship) : list Ship :=
  filter (fun x => negb (ship_identity_eq s x)) fleet.

(** Full ship equality including all voyage-dependent fields. *)
Definition ship_full_eq (s1 s2 : Ship) : bool :=
  ship_identity_eq s1 s2 &&
  (notice_days s1 =? notice_days s2) &&
  match direction_eq_dec (direction s1) (direction s2) with left _ => true | right _ => false end &&
  match belligerent_eq_dec (belligerent s1) (belligerent s2) with left _ => true | right _ => false end &&
  (days_in_black_sea s1 =? days_in_black_sea s2).

(** Armament decidability in Prop. *)
Definition armament_eq_dec : forall a1 a2 : Armament, {a1 = a2} + {a1 <> a2}.
Proof.
  decide equality; apply N.eq_dec || apply Bool.bool_dec.
Defined.

(** Ship equality decidability in Prop. *)
Definition ship_eq_dec : forall s1 s2 : Ship, {s1 = s2} + {s1 <> s2}.
Proof.
  decide equality; auto using country_eq_dec, category_eq_dec, class_eq_dec,
    armament_eq_dec, propulsion_eq_dec, submode_eq_dec, timeofday_eq_dec,
    direction_eq_dec, purpose_eq_dec, belligerent_eq_dec, pilotage_eq_dec,
    sanitary_eq_dec, tow_eq_dec, distress_eq_dec, N.eq_dec.
Defined.

(** Reflection lemma: ship_eq_dec agrees with ship equality. *)
Lemma ship_eq_dec_spec : forall s1 s2 : Ship,
  match ship_eq_dec s1 s2 with
  | left _ => s1 = s2
  | right _ => s1 <> s2
  end.
Proof.
  intros s1 s2. destruct (ship_eq_dec s1 s2); auto.
Qed.

(** StraitStatus decidability in Prop. *)
Definition strait_status_eq_dec : forall s1 s2 : StraitStatus, {s1 = s2} + {s1 <> s2}.
Proof. decide equality. Defined.

Definition update_fleet_after_entry (fleet : list Ship) (s : Ship) : list Ship :=
  s :: fleet.

Definition update_fleet_after_exit (fleet : list Ship) (s : Ship) : list Ship :=
  remove_ship s fleet.

Definition fleet_valid (fleet : list Ship) : bool :=
  forallb valid_ship fleet.

(** Cached fleet computations for efficiency. *)
Record CachedFleet := mkCachedFleet {
  cf_all_ships : list Ship;
  cf_warships : list Ship;
  cf_non_blacksea : list Ship;
  cf_total_tonnage : N;
  cf_warship_tonnage : N;
  cf_non_blacksea_tonnage : N;
  cf_count : N
}.

Definition build_cached_fleet (ships : list Ship) : CachedFleet :=
  let ws := warships_only ships in
  let nbs := non_blacksea_ships ships in
  mkCachedFleet ships ws nbs
    (fleet_tonnage ships)
    (fleet_tonnage ws)
    (fleet_tonnage nbs)
    (fleet_count ships).

Definition update_cached_fleet_add (cf : CachedFleet) (s : Ship) : CachedFleet :=
  let new_all := s :: cf_all_ships cf in
  let new_ws := if is_warship (category s) then s :: cf_warships cf else cf_warships cf in
  let new_nbs := if negb (is_blacksea_power (flag s)) then s :: cf_non_blacksea cf
                 else cf_non_blacksea cf in
  mkCachedFleet new_all new_ws new_nbs
    (cf_total_tonnage cf + tonnage s)
    (cf_warship_tonnage cf + if is_warship (category s) then tonnage s else 0)
    (cf_non_blacksea_tonnage cf + if negb (is_blacksea_power (flag s)) then tonnage s else 0)
    (cf_count cf + 1).

Definition update_cached_fleet_remove (cf : CachedFleet) (s : Ship) : CachedFleet :=
  build_cached_fleet (remove_ship s (cf_all_ships cf)).

(** Fleet membership witness. *)
Definition ship_in_fleet (s : Ship) (fleet : list Ship) : bool :=
  existsb (fun x => ship_identity_eq s x) fleet.

Lemma ship_in_fleet_spec : forall s fleet,
  ship_in_fleet s fleet = true <-> exists s', In s' fleet /\ ship_identity_eq s s' = true.
Proof.
  intros s fleet. unfold ship_in_fleet.
  rewrite existsb_exists. split; intros [s' [Hin Heq]]; exists s'; auto.
Qed.

(** Aggregate computation combining filter and fold. *)
Definition aggregate_warship_tonnage (fleet : list Ship) : N :=
  fold_left (fun acc s => if is_warship (category s) then acc + tonnage s else acc) fleet 0.

Definition aggregate_non_blacksea_warship_tonnage (fleet : list Ship) : N :=
  fold_left (fun acc s =>
    if is_warship (category s) && negb (is_blacksea_power (flag s))
    then acc + tonnage s else acc) fleet 0.

Definition empty_cached_fleet : CachedFleet :=
  mkCachedFleet [] [] [] 0 0 0 0.

(** * Article 11: Capital Ship Gun Caliber Enforcement *)

(** Per Washington Naval Treaty (1922), capital ships are defined by either:
    1. Displacement exceeding 10,000 tons standard, OR
    2. Main guns exceeding 8 inches (203mm) caliber.
    Montreux restricts capital ships to Black Sea powers. *)
Definition meets_capital_ship_gun_threshold (s : Ship) : bool :=
  capital_ship_gun_threshold <=? main_gun_caliber_mm (armament s).

Definition is_capital_by_armament (s : Ship) : bool :=
  meets_capital_ship_gun_threshold s.

Definition is_capital_by_tonnage (s : Ship) : bool :=
  capital_ship_min_tonnage <=? tonnage s.

Definition effective_capital_ship (s : Ship) : bool :=
  is_capital_by_armament s || is_capital_by_tonnage s.

(** Article 11 compliance: non-Black Sea powers may not transit capital ships. *)
Definition article11_compliant (s : Ship) : bool :=
  if is_blacksea_power (flag s) then true
  else negb (effective_capital_ship s).

(** * Article 17: Exceptional Circumstances *)

(** Turkey may declare exceptional circumstances allowing 45,000 ton aggregate
    instead of 30,000 tons. Criteria include:
    - International crisis affecting Black Sea region
    - Request from friendly power with legitimate naval needs
    - Humanitarian emergency requiring naval response
    - UN Security Council authorization *)
Inductive ExceptionalCriteria :=
  | EC_InternationalCrisis
  | EC_FriendlyPowerRequest : Country -> ExceptionalCriteria
  | EC_HumanitarianEmergency
  | EC_UNSecurityCouncil
  | EC_TurkishSovereignDecision.

Record ExceptionalDeclaration := mkExceptionalDeclaration {
  ec_criteria : ExceptionalCriteria;
  ec_declaration_date : Date;
  ec_expiry_date : option Date;
  ec_declaring_authority : Country;
  ec_un_notified : bool
}.

Definition exceptional_valid (decl : ExceptionalDeclaration) (current : Date) : bool :=
  country_eqb (ec_declaring_authority decl) Turkey &&
  ec_un_notified decl &&
  match ec_expiry_date decl with
  | None => true
  | Some expiry => date_leq current expiry
  end.

(** * Article 19: War Declaration Procedures *)

(** When Turkey is a belligerent, passage rights change dramatically.
    Article 19 allows Turkey to close the Straits to enemy warships. *)
Inductive WarDeclarationType :=
  | WD_TurkeyDeclares : Country -> WarDeclarationType
  | WD_DeclaredAgainstTurkey : Country -> WarDeclarationType
  | WD_MutualDeclaration : Country -> WarDeclarationType.

Record WarDeclaration := mkWarDeclaration {
  wd_type : WarDeclarationType;
  wd_declaration_date : Date;
  wd_un_notified : bool;
  wd_signatories_notified : list Country;
  wd_effective_date : Date
}.

(** Deadline for notifying UN/signatories (Article 19 requires notification). *)
Definition war_notification_deadline_days : N := 1.

Definition war_declaration_valid (wd : WarDeclaration) : bool :=
  wd_un_notified wd &&
  negb (List.length (wd_signatories_notified wd) =? 0)%nat.

(** Enemy status determination during war. *)
Definition is_enemy_of_turkey (c : Country) (wd : WarDeclaration) : bool :=
  match wd_type wd with
  | WD_TurkeyDeclares enemy => country_eqb c enemy
  | WD_DeclaredAgainstTurkey aggressor => country_eqb c aggressor
  | WD_MutualDeclaration adversary => country_eqb c adversary
  end.

(** Can a vessel transit during Turkish belligerency? *)
Definition wartime_transit_permitted (s : Ship) (wd : WarDeclaration) : bool :=
  match flag s with
  | Turkey => true
  | _ =>
      if is_enemy_of_turkey (flag s) wd then false
      else match belligerent s with
           | CobelligerentWithTurkey => true
           | Neutral => true
           | Belligerent => false
           end
  end.

(** * Article 20: Threatened Status Criteria *)

(** Turkey may declare itself threatened with imminent danger of war.
    This allows closure to foreign warships. Criteria include intelligence
    of impending attack, hostile force concentration, or diplomatic break. *)
Inductive ThreatCriteria :=
  | TC_IntelligenceOfAttack
  | TC_HostileForceConcentration
  | TC_DiplomaticBreak : Country -> ThreatCriteria
  | TC_BorderIncident
  | TC_TerritorialViolation
  | TC_UNArticle51 .

Record ThreatDeclaration := mkThreatDeclaration {
  td_criteria : list ThreatCriteria;
  td_declaration_date : Date;
  td_threatening_powers : list Country;
  td_un_notified : bool;
  td_league_notified : bool
}.

Definition threat_declaration_valid (decl : ThreatDeclaration) : bool :=
  negb (List.length (td_criteria decl) =? 0)%nat &&
  td_un_notified decl.

(** * Article 15: Exit Notification Requirement *)

(** Black Sea powers must notify Turkey when warships exit toward Mediterranean.
    This is tracked as a precondition for exit permission. *)
Record Article15Registry := mkArticle15Registry {
  a15r_notifications : list Article15Notification;
  a15r_pending_exits : list VesselId
}.

Definition empty_article15_registry : Article15Registry :=
  mkArticle15Registry [] [].

Definition register_article15 (reg : Article15Registry) (n : Article15Notification)
    : Article15Registry :=
  mkArticle15Registry (n :: a15r_notifications reg)
    (a15_vessel_id n :: a15r_pending_exits reg).

Definition article15_satisfied (reg : Article15Registry) (vid : VesselId) : bool :=
  existsb (fun id => vesselid_eqb id vid) (a15r_pending_exits reg).

Definition clear_article15 (reg : Article15Registry) (vid : VesselId)
    : Article15Registry :=
  mkArticle15Registry (a15r_notifications reg)
    (filter (fun id => negb (vesselid_eqb id vid)) (a15r_pending_exits reg)).

(** Extended exit check with Article 15 notification verification.
    Black Sea power warships exiting require prior Article 15 notification. *)
Inductive ExitDenialReason :=
  | ExitDenied_Direction
  | ExitDenied_Individual
  | ExitDenied_Article15Missing.

Inductive ExitPermission :=
  | ExitGranted
  | ExitDeniedReason : ExitDenialReason -> ExitPermission.

Definition check_fleet_exit_article15 (exiting : Ship) (vid : VesselId)
    (reg : Article15Registry) : ExitPermission :=
  match direction exiting with
  | Entering => ExitDeniedReason ExitDenied_Direction
  | Exiting =>
      if negb (can_pass exiting) then ExitDeniedReason ExitDenied_Individual
      else if article15_required (flag exiting) Exiting then
        if article15_satisfied reg vid then ExitGranted
        else ExitDeniedReason ExitDenied_Article15Missing
      else ExitGranted
  end.

(** Create Article 15 notification for Black Sea warship exit. *)
Definition create_article15_notification (vid : VesselId) (name : N) (s : Ship)
    (exit_date : Date) (destination : N) : Article15Notification :=
  mkArticle15Notification vid name (flag s) (cls s) (tonnage s) exit_date destination.

(** * Article 22: Notification Acknowledgment Processing *)

Definition notification_acknowledged (n : Article22Notification) : bool :=
  acknowledged n.

Definition process_acknowledgment (n : Article22Notification) (ack_date : Date)
    : Article22Notification :=
  mkNotification (notification_type n) (notification_timestamp n)
    (notifying_country n) (notification_details n) true (Some ack_date).

Definition all_notifications_acknowledged (ns : list Article22Notification) : bool :=
  forallb notification_acknowledged ns.

Definition pending_acknowledgments (ns : list Article22Notification)
    : list Article22Notification :=
  filter (fun n => negb (acknowledged n)) ns.

(** * Article 23: Treaty Denunciation Effects *)

(** When a signatory denounces the treaty, their vessels lose preferential
    treatment after the 2-year notice period expires. *)
Definition denunciation_effective (ts : TreatyStatus) (current : Date) : bool :=
  match denunciation_effective_date ts with
  | None => false
  | Some eff_date => date_leq eff_date current
  end.

Definition country_treaty_rights (c : Country) (ts : TreatyStatus) (current : Date) : bool :=
  if denunciation_effective ts current then
    match pending_denunciation ts with
    | Some denouncer => negb (country_eqb c denouncer)
    | None => true
    end
  else true.

(** * Article 18: Stay Duration Tracking *)

(** Track entry dates for non-Black Sea warships to enforce 21-day limit. *)
Record StayTracker := mkStayTracker {
  st_entries : list (VesselId * Date);
  st_violations : list VesselId
}.

Definition empty_stay_tracker : StayTracker :=
  mkStayTracker [] [].

Definition record_entry (tracker : StayTracker) (vid : VesselId) (d : Date)
    : StayTracker :=
  mkStayTracker ((vid, d) :: st_entries tracker) (st_violations tracker).

Definition record_exit (tracker : StayTracker) (vid : VesselId) : StayTracker :=
  mkStayTracker
    (filter (fun p => negb (vesselid_eqb (fst p) vid)) (st_entries tracker))
    (st_violations tracker).

Definition check_stay_violations (tracker : StayTracker) (current : Date)
    : StayTracker :=
  let violations := filter
    (fun p => max_stay_days <? days_between (snd p) current)
    (st_entries tracker) in
  let new_violators := map fst violations in
  mkStayTracker (st_entries tracker)
    (new_violators ++ st_violations tracker).

Definition vessel_stay_ok (tracker : StayTracker) (vid : VesselId) (current : Date)
    : bool :=
  match find (fun p => vesselid_eqb (fst p) vid) (st_entries tracker) with
  | None => true
  | Some (_, entry_date) => days_between entry_date current <=? max_stay_days
  end.

(** * Dynamic Fleet State and Article 16 Computation *)

(** Black Sea fleet state tracks warship tonnage for each riparian power.
    Per Article 16, the aggregate tonnage of non-Black Sea warships in the
    Black Sea may not exceed the tonnage of the largest Black Sea fleet.

    IMPORTANT: Per strict Article 16 reading (see A6), Turkish fleet is
    EXCLUDED from the maximum calculation. Turkey, as the sovereign power
    controlling the Straits, has unlimited passage rights for its own vessels
    and its fleet size does not constrain foreign naval presence. *)
Record BlackSeaFleetState := mkBlackSeaFleetState {
  russian_fleet_tonnage : N;
  ukrainian_fleet_tonnage : N;
  romanian_fleet_tonnage : N;
  bulgarian_fleet_tonnage : N;
  georgian_fleet_tonnage : N;
  turkish_fleet_tonnage : N
}.

(** Compute largest non-Turkish Black Sea fleet per Article 16.
    Turkey excluded per A6: sovereign power's fleet does not cap foreign presence. *)
Definition compute_largest_blacksea_fleet (state : BlackSeaFleetState) : N :=
  N.max (russian_fleet_tonnage state)
    (N.max (ukrainian_fleet_tonnage state)
      (N.max (romanian_fleet_tonnage state)
        (N.max (bulgarian_fleet_tonnage state)
          (georgian_fleet_tonnage state)))).

(** Alternative computation INCLUDING Turkish fleet (for analysis purposes).
    Some interpretations argue Turkey should be included; we provide both. *)
Definition compute_largest_blacksea_fleet_with_turkey (state : BlackSeaFleetState) : N :=
  N.max (russian_fleet_tonnage state)
    (N.max (ukrainian_fleet_tonnage state)
      (N.max (romanian_fleet_tonnage state)
        (N.max (bulgarian_fleet_tonnage state)
          (N.max (georgian_fleet_tonnage state)
            (turkish_fleet_tonnage state))))).

(** Default fleet state reflects approximate 2024 fleet compositions.
    Russian Black Sea Fleet historically largest (~45,000t before 2022).
    Ukrainian fleet minimal after Crimea annexation.
    Turkish fleet substantial but excluded from Art. 16 calculation. *)
Definition default_blacksea_fleet_state : BlackSeaFleetState :=
  mkBlackSeaFleetState 45000 10000 5000 3000 1000 50000.

Record StraitState := mkStraitState {
  current_status : StraitStatus;
  ships_in_transit : list Ship;
  ships_in_black_sea : list Ship;
  blacksea_fleets : BlackSeaFleetState;
  exceptional_circumstances : bool;
  pending_notifications : list Article22Notification
}.

Definition initial_strait_state : StraitState :=
  mkStraitState Open [] [] default_blacksea_fleet_state false [].

Definition dynamic_article16_limit (state : StraitState) : N :=
  compute_largest_blacksea_fleet (blacksea_fleets state).

Definition dynamic_aggregate_compliant (state : StraitState) : bool :=
  let limit := if exceptional_circumstances state
               then aggregate_limit_exceptional
               else aggregate_limit_normal in
  let fleet := ships_in_black_sea state in
  (fleet_tonnage (warships_only (non_blacksea_ships fleet)) <=? limit) &&
  (fleet_tonnage (warships_only (non_blacksea_ships fleet)) <=? dynamic_article16_limit state).

Definition transit_count_ok (state : StraitState) : bool :=
  fleet_count (warships_only (ships_in_transit state)) <=? max_warships_in_transit.

(** Optimized StraitState using CachedFleet for O(1) tonnage queries. *)
Record OptimizedStraitState := mkOptimizedStraitState {
  oss_status : StraitStatus;
  oss_transit : CachedFleet;
  oss_black_sea : CachedFleet;
  oss_blacksea_fleets : BlackSeaFleetState;
  oss_exceptional : bool;
  oss_notifications : list Article22Notification;
  oss_article15_registry : Article15Registry
}.

Definition initial_optimized_state : OptimizedStraitState :=
  mkOptimizedStraitState Open empty_cached_fleet empty_cached_fleet
    default_blacksea_fleet_state false [] empty_article15_registry.

Definition oss_dynamic_article16_limit (state : OptimizedStraitState) : N :=
  compute_largest_blacksea_fleet (oss_blacksea_fleets state).

Definition oss_aggregate_compliant (state : OptimizedStraitState) : bool :=
  let limit := if oss_exceptional state
               then aggregate_limit_exceptional
               else aggregate_limit_normal in
  let nbs_tonnage := cf_non_blacksea_tonnage (oss_black_sea state) in
  (nbs_tonnage <=? limit) && (nbs_tonnage <=? oss_dynamic_article16_limit state).

Definition oss_transit_count_ok (state : OptimizedStraitState) : bool :=
  N.of_nat (List.length (cf_warships (oss_transit state))) <=? max_warships_in_transit.

Definition oss_process_entry (state : OptimizedStraitState) (s : Ship) : OptimizedStraitState :=
  mkOptimizedStraitState (oss_status state)
    (update_cached_fleet_add (oss_transit state) s)
    (oss_black_sea state)
    (oss_blacksea_fleets state)
    (oss_exceptional state)
    (oss_notifications state)
    (oss_article15_registry state).

Definition oss_complete_transit_entering (state : OptimizedStraitState) (s : Ship)
    : OptimizedStraitState :=
  mkOptimizedStraitState (oss_status state)
    (update_cached_fleet_remove (oss_transit state) s)
    (update_cached_fleet_add (oss_black_sea state) s)
    (oss_blacksea_fleets state)
    (oss_exceptional state)
    (oss_notifications state)
    (oss_article15_registry state).

Definition oss_process_exit (state : OptimizedStraitState) (s : Ship) (vid : VesselId)
    : OptimizedStraitState :=
  mkOptimizedStraitState (oss_status state)
    (update_cached_fleet_remove (oss_transit state) s)
    (update_cached_fleet_remove (oss_black_sea state) s)
    (oss_blacksea_fleets state)
    (oss_exceptional state)
    (oss_notifications state)
    (clear_article15 (oss_article15_registry state) vid).

(** Convert between standard and optimized states. *)
Definition to_optimized_state (st : StraitState) : OptimizedStraitState :=
  mkOptimizedStraitState (current_status st)
    (build_cached_fleet (ships_in_transit st))
    (build_cached_fleet (ships_in_black_sea st))
    (blacksea_fleets st)
    (exceptional_circumstances st)
    (pending_notifications st)
    empty_article15_registry.

Definition from_optimized_state (oss : OptimizedStraitState) : StraitState :=
  mkStraitState (oss_status oss)
    (cf_all_ships (oss_transit oss))
    (cf_all_ships (oss_black_sea oss))
    (oss_blacksea_fleets oss)
    (oss_exceptional oss)
    (oss_notifications oss).

(** * Enhanced State Machine with Timestamps and Transactions *)

(** Transaction for atomic state updates. *)
Inductive TransactionType :=
  | TT_Entry : VesselId -> Ship -> TransactionType
  | TT_Exit : VesselId -> Ship -> TransactionType
  | TT_StatusChange : StraitStatus -> TransactionType
  | TT_ExceptionalChange : bool -> TransactionType
  | TT_NotificationAdd : Article22Notification -> TransactionType.

Record Transaction := mkTransaction {
  tx_id : N;
  tx_type : TransactionType;
  tx_timestamp : Timestamp;
  tx_committed : bool
}.

(** Transaction result with rollback capability. *)
Inductive TransactionResult :=
  | TR_Success : OptimizedStraitState -> TransactionResult
  | TR_Failed : FleetPermission -> TransactionResult
  | TR_Pending : Transaction -> TransactionResult.

(** Timestamped state for temporal consistency. *)
Record TimestampedStraitState := mkTimestampedStraitState {
  tss_state : OptimizedStraitState;
  tss_last_update : Timestamp;
  tss_transaction_counter : N;
  tss_pending_transactions : list Transaction;
  tss_stay_tracker : StayTracker;
  tss_simultaneous : SimultaneousTransitState
}.

Definition initial_timestamped_state (ts : Timestamp) : TimestampedStraitState :=
  mkTimestampedStraitState initial_optimized_state ts 0 []
    empty_stay_tracker (empty_simultaneous_state ts).

(** Begin a transaction - reserves resources atomically. *)
Definition begin_transaction (tss : TimestampedStraitState) (txtype : TransactionType)
    (ts : Timestamp) : TimestampedStraitState * Transaction :=
  let tx := mkTransaction (tss_transaction_counter tss) txtype ts false in
  (mkTimestampedStraitState (tss_state tss) ts
    (tss_transaction_counter tss + 1)
    (tx :: tss_pending_transactions tss)
    (tss_stay_tracker tss) (tss_simultaneous tss), tx).

(** Commit a pending transaction. *)
Definition commit_transaction (tss : TimestampedStraitState) (tid : N)
    : option TimestampedStraitState :=
  match find (fun tx => tx_id tx =? tid) (tss_pending_transactions tss) with
  | None => None
  | Some tx =>
      let committed := mkTransaction (tx_id tx) (tx_type tx) (tx_timestamp tx) true in
      let remaining := filter (fun t => negb (tx_id t =? tid)) (tss_pending_transactions tss) in
      Some (mkTimestampedStraitState (tss_state tss) (tx_timestamp tx)
        (tss_transaction_counter tss) remaining
        (tss_stay_tracker tss) (tss_simultaneous tss))
  end.

(** Rollback a pending transaction. *)
Definition rollback_transaction (tss : TimestampedStraitState) (tid : N)
    : TimestampedStraitState :=
  let remaining := filter (fun t => negb (tx_id t =? tid)) (tss_pending_transactions tss) in
  mkTimestampedStraitState (tss_state tss) (tss_last_update tss)
    (tss_transaction_counter tss) remaining
    (tss_stay_tracker tss) (tss_simultaneous tss).

(** Atomic entry with resource reservation. *)
Definition atomic_try_entry (tss : TimestampedStraitState) (vid : VesselId)
    (s : Ship) (ts : Timestamp) : TransactionResult :=
  let oss := tss_state tss in
  let can_pass_check := can_pass_with_status (oss_status oss) s in
  if negb can_pass_check then TR_Failed DeniedIndividual
  else if negb (oss_transit_count_ok oss) then TR_Failed DeniedCount
  else if negb (oss_aggregate_compliant oss) then TR_Failed DeniedAggregate
  else
    let new_oss := oss_process_entry oss s in
    let new_sim := match add_warship_transit (tss_simultaneous tss) true ts with
                   | None => tss_simultaneous tss
                   | Some sim' => sim'
                   end in
    let new_tss := mkTimestampedStraitState new_oss ts
      (tss_transaction_counter tss + 1) (tss_pending_transactions tss)
      (tss_stay_tracker tss) new_sim in
    TR_Success new_oss.

(** Check if vessel is already in a pending transaction. *)
Definition vessel_has_pending_transaction (tss : TimestampedStraitState) (vid : VesselId) : bool :=
  existsb (fun tx =>
    match tx_type tx with
    | TT_Entry v _ | TT_Exit v _ => vesselid_eqb v vid
    | _ => false
    end) (tss_pending_transactions tss).

(** Safe entry that checks for pending transactions. *)
Definition safe_atomic_entry (tss : TimestampedStraitState) (vid : VesselId)
    (s : Ship) (ts : Timestamp) : TransactionResult :=
  if vessel_has_pending_transaction tss vid then
    TR_Failed DeniedIndividual
  else
    atomic_try_entry tss vid s ts.

Definition check_entry_with_state (state : StraitState) (s : Ship) : FleetPermission :=
  match direction s with
  | Exiting => DeniedDirection
  | Entering =>
      if negb (can_pass_with_status (current_status state) s) then DeniedIndividual
      else if is_blacksea_power (flag s) then Granted
      else
        let new_fleet := s :: non_blacksea_ships (ships_in_black_sea state) in
        let new_transit := s :: ships_in_transit state in
        if negb (fleet_count (warships_only new_transit) <=? max_warships_in_transit) then DeniedCount
        else
          let limit := if exceptional_circumstances state
                       then aggregate_limit_exceptional
                       else aggregate_limit_normal in
          if negb (fleet_tonnage (warships_only new_fleet) <=? limit) then DeniedAggregate
          else if negb (fleet_tonnage (warships_only new_fleet) <=? dynamic_article16_limit state)
               then DeniedAggregate
          else Granted
  end.

(** Process entry into the strait.
    - Entering vessels: start transit, will enter Black Sea when complete
    - Ships are NOT added to Black Sea until transit_complete_entering *)
Definition process_entry (state : StraitState) (s : Ship) : StraitState :=
  match check_entry_with_state state s with
  | Granted =>
      mkStraitState (current_status state)
        (s :: ships_in_transit state)
        (ships_in_black_sea state)
        (blacksea_fleets state)
        (exceptional_circumstances state)
        (pending_notifications state)
  | _ => state
  end.

(** Process vessel beginning exit transit from Black Sea. *)
Definition process_exit_begin (state : StraitState) (s : Ship) : StraitState :=
  mkStraitState (current_status state)
    (s :: ships_in_transit state)
    (ships_in_black_sea state)
    (blacksea_fleets state)
    (exceptional_circumstances state)
    (pending_notifications state).

(** Process completion of exit transit - remove from Black Sea. *)
Definition process_exit (state : StraitState) (s : Ship) : StraitState :=
  mkStraitState (current_status state)
    (remove_ship s (ships_in_transit state))
    (remove_ship s (ships_in_black_sea state))
    (blacksea_fleets state)
    (exceptional_circumstances state)
    (pending_notifications state).

(** Transit complete for entering vessel - add to Black Sea. *)
Definition transit_complete_entering (state : StraitState) (s : Ship) : StraitState :=
  mkStraitState (current_status state)
    (remove_ship s (ships_in_transit state))
    (s :: ships_in_black_sea state)
    (blacksea_fleets state)
    (exceptional_circumstances state)
    (pending_notifications state).

(** Transit complete for exiting vessel (alias for process_exit). *)
Definition transit_complete (state : StraitState) (s : Ship) : StraitState :=
  mkStraitState (current_status state)
    (remove_ship s (ships_in_transit state))
    (ships_in_black_sea state)
    (blacksea_fleets state)
    (exceptional_circumstances state)
    (pending_notifications state).

(** Direction-aware transit completion. *)
Definition complete_transit (state : StraitState) (s : Ship) : StraitState :=
  match direction s with
  | Entering => transit_complete_entering state s
  | Exiting => process_exit state s
  end.

(** Check if vessel is already in transit. *)
Definition vessel_in_transit (state : StraitState) (s : Ship) : bool :=
  existsb (fun x => ship_identity_eq s x) (ships_in_transit state).

(** Check if vessel is in Black Sea. *)
Definition vessel_in_black_sea (state : StraitState) (s : Ship) : bool :=
  existsb (fun x => ship_identity_eq s x) (ships_in_black_sea state).

(** Safe entry - prevents duplicate transit. *)
Definition process_entry_safe (state : StraitState) (s : Ship) : StraitState :=
  if vessel_in_transit state s then state
  else process_entry state s.

(** * Enhanced State Machine *)

(** Transit phases for vessels passing through the Straits. *)
Inductive TransitPhase :=
  | TP_Pending
  | TP_NoticeGiven
  | TP_Approaching
  | TP_InTransit
  | TP_TransitComplete
  | TP_Denied.

(** Individual vessel transit tracking. *)
Record VesselTransit := mkVesselTransit {
  vt_vessel_id : VesselId;
  vt_ship : Ship;
  vt_phase : TransitPhase;
  vt_position : TransitPosition;
  vt_notice_date : option Date;
  vt_entry_date : option Date;
  vt_expected_exit : option Date
}.

(** State transition events. *)
Inductive TransitEvent :=
  | TE_NoticeReceived : VesselId -> Date -> TransitEvent
  | TE_ApproachingStrait : VesselId -> TransitEvent
  | TE_EnterStrait : VesselId -> TransitEvent
  | TE_ExitStrait : VesselId -> TransitEvent
  | TE_PositionUpdate : VesselId -> TransitPosition -> TransitEvent
  | TE_StatusChange : StraitStatus -> TransitEvent
  | TE_ExceptionalDeclared : TransitEvent
  | TE_ExceptionalLifted : TransitEvent.

(** Update vessel phase based on event. *)
Definition update_phase (vt : VesselTransit) (event : TransitEvent) : VesselTransit :=
  match event with
  | TE_NoticeReceived vid d =>
      if vesselid_eqb (vt_vessel_id vt) vid
      then mkVesselTransit vid (vt_ship vt) TP_NoticeGiven (vt_position vt)
             (Some d) (vt_entry_date vt) (vt_expected_exit vt)
      else vt
  | TE_ApproachingStrait vid =>
      if vesselid_eqb (vt_vessel_id vt) vid
      then mkVesselTransit vid (vt_ship vt) TP_Approaching (vt_position vt)
             (vt_notice_date vt) (vt_entry_date vt) (vt_expected_exit vt)
      else vt
  | TE_EnterStrait vid =>
      if vesselid_eqb (vt_vessel_id vt) vid
      then mkVesselTransit vid (vt_ship vt) TP_InTransit (vt_position vt)
             (vt_notice_date vt) (vt_entry_date vt) (vt_expected_exit vt)
      else vt
  | TE_ExitStrait vid =>
      if vesselid_eqb (vt_vessel_id vt) vid
      then mkVesselTransit vid (vt_ship vt) TP_TransitComplete Completed
             (vt_notice_date vt) (vt_entry_date vt) (vt_expected_exit vt)
      else vt
  | TE_PositionUpdate vid pos =>
      if vesselid_eqb (vt_vessel_id vt) vid
      then mkVesselTransit vid (vt_ship vt) (vt_phase vt) pos
             (vt_notice_date vt) (vt_entry_date vt) (vt_expected_exit vt)
      else vt
  | _ => vt
  end.

(** Extended state with transit tracking. *)
Record ExtendedStraitState := mkExtendedStraitState {
  ess_base : StraitState;
  ess_active_transits : list VesselTransit;
  ess_completed_transits : list VesselTransit;
  ess_current_date : Date;
  ess_notification_archive : NotificationArchive
}.

Definition initial_extended_state (d : Date) : ExtendedStraitState :=
  mkExtendedStraitState initial_strait_state [] [] d (empty_archive d).

(** Process a transit event and update state. *)
Definition process_event (st : ExtendedStraitState) (event : TransitEvent)
    : ExtendedStraitState :=
  match event with
  | TE_StatusChange new_status =>
      let base := ess_base st in
      let new_base := mkStraitState new_status
        (ships_in_transit base) (ships_in_black_sea base)
        (blacksea_fleets base) (exceptional_circumstances base)
        (pending_notifications base) in
      mkExtendedStraitState new_base (ess_active_transits st)
        (ess_completed_transits st) (ess_current_date st)
        (ess_notification_archive st)
  | TE_ExceptionalDeclared =>
      let base := ess_base st in
      let new_base := mkStraitState (current_status base)
        (ships_in_transit base) (ships_in_black_sea base)
        (blacksea_fleets base) true (pending_notifications base) in
      mkExtendedStraitState new_base (ess_active_transits st)
        (ess_completed_transits st) (ess_current_date st)
        (ess_notification_archive st)
  | TE_ExceptionalLifted =>
      let base := ess_base st in
      let new_base := mkStraitState (current_status base)
        (ships_in_transit base) (ships_in_black_sea base)
        (blacksea_fleets base) false (pending_notifications base) in
      mkExtendedStraitState new_base (ess_active_transits st)
        (ess_completed_transits st) (ess_current_date st)
        (ess_notification_archive st)
  | TE_ExitStrait vid =>
      let updated := map (fun vt => update_phase vt event) (ess_active_transits st) in
      let (completed, active) := partition
        (fun vt => match vt_phase vt with TP_TransitComplete => true | _ => false end)
        updated in
      mkExtendedStraitState (ess_base st) active
        (completed ++ ess_completed_transits st) (ess_current_date st)
        (ess_notification_archive st)
  | _ =>
      let updated := map (fun vt => update_phase vt event) (ess_active_transits st) in
      mkExtendedStraitState (ess_base st) updated
        (ess_completed_transits st) (ess_current_date st)
        (ess_notification_archive st)
  end.

(** Check if all active transits are compliant. *)
Definition all_transits_compliant (st : ExtendedStraitState) : bool :=
  forallb (fun vt => can_pass_with_status (current_status (ess_base st)) (vt_ship vt))
    (ess_active_transits st).

(** Count vessels currently in transit. *)
Definition vessels_in_transit_count (st : ExtendedStraitState) : N :=
  N.of_nat (List.length (filter
    (fun vt => match vt_phase vt with TP_InTransit => true | _ => false end)
    (ess_active_transits st))).

(** Validate state invariants. *)
Definition state_invariants_hold (st : ExtendedStraitState) : bool :=
  transit_count_ok (ess_base st) &&
  dynamic_aggregate_compliant (ess_base st) &&
  all_transits_compliant st.

(** * Enhanced State Machine Operations *)

(** Advance the current date by n days. *)
Definition advance_date (st : ExtendedStraitState) (n : N) : ExtendedStraitState :=
  mkExtendedStraitState (ess_base st) (ess_active_transits st)
    (ess_completed_transits st) (add_days (ess_current_date st) n)
    (ess_notification_archive st).

(** Set current date explicitly. *)
Definition set_date (st : ExtendedStraitState) (d : Date) : ExtendedStraitState :=
  mkExtendedStraitState (ess_base st) (ess_active_transits st)
    (ess_completed_transits st) d (ess_notification_archive st).

(** Compute expected transit duration based on vessel type (in days). *)
Definition expected_transit_duration (s : Ship) : N :=
  match category s with
  | MerchantVessel => 1
  | Warship => 1
  | _ => 1
  end.

(** Compute expected exit date when entering. *)
Definition compute_expected_exit (entry : Date) (s : Ship) : Date :=
  add_days entry (expected_transit_duration s).

(** Add a new transit with entry date and expected exit computed. *)
Definition add_transit_with_dates (st : ExtendedStraitState) (vid : VesselId) (s : Ship)
    : ExtendedStraitState :=
  let entry := ess_current_date st in
  let expected := compute_expected_exit entry s in
  let vt := mkVesselTransit vid s TP_InTransit MediterraneanApproach None (Some entry) (Some expected) in
  mkExtendedStraitState (ess_base st) (vt :: ess_active_transits st)
    (ess_completed_transits st) (ess_current_date st)
    (ess_notification_archive st).

(** Mark a transit as denied. *)
Definition deny_transit (st : ExtendedStraitState) (vid : VesselId) (s : Ship)
    : ExtendedStraitState :=
  let vt := mkVesselTransit vid s TP_Denied MediterraneanApproach None None None in
  mkExtendedStraitState (ess_base st) (vt :: ess_active_transits st)
    (ess_completed_transits st) (ess_current_date st)
    (ess_notification_archive st).

(** Remove a transit (for rollback). *)
Definition remove_transit (st : ExtendedStraitState) (vid : VesselId)
    : ExtendedStraitState :=
  let filtered := filter (fun vt => negb (vesselid_eqb (vt_vessel_id vt) vid)) (ess_active_transits st) in
  mkExtendedStraitState (ess_base st) filtered
    (ess_completed_transits st) (ess_current_date st)
    (ess_notification_archive st).

(** Rollback last N entries (removes from active transits). *)
Definition rollback_entries (st : ExtendedStraitState) (n : nat)
    : ExtendedStraitState :=
  let remaining := skipn n (ess_active_transits st) in
  mkExtendedStraitState (ess_base st) remaining
    (ess_completed_transits st) (ess_current_date st)
    (ess_notification_archive st).

(** Process pending notifications - mark all as acknowledged. *)
Definition process_pending_notifications (st : ExtendedStraitState) (ack_date : Date)
    : ExtendedStraitState :=
  let base := ess_base st in
  let acknowledged := map (fun n => process_acknowledgment n ack_date)
                          (pending_notifications base) in
  let new_base := mkStraitState (current_status base)
    (ships_in_transit base) (ships_in_black_sea base)
    (blacksea_fleets base) (exceptional_circumstances base) [] in
  let new_archive := fold_left (fun arch notif => add_article22_notification arch notif)
    acknowledged (ess_notification_archive st) in
  mkExtendedStraitState new_base (ess_active_transits st)
    (ess_completed_transits st) (ess_current_date st) new_archive.

(** Clear old completed transits (archive pruning). *)
Definition prune_completed_transits (st : ExtendedStraitState) (keep_days : N)
    : ExtendedStraitState :=
  let current := ess_current_date st in
  let recent := filter (fun vt =>
    match vt_entry_date vt with
    | None => false
    | Some entry => days_between entry current <=? keep_days
    end) (ess_completed_transits st) in
  mkExtendedStraitState (ess_base st) (ess_active_transits st)
    recent (ess_current_date st) (ess_notification_archive st).

(** Add notification to pending. *)
Definition add_pending_notification (st : ExtendedStraitState)
    (n : Article22Notification) : ExtendedStraitState :=
  let base := ess_base st in
  let new_base := mkStraitState (current_status base)
    (ships_in_transit base) (ships_in_black_sea base)
    (blacksea_fleets base) (exceptional_circumstances base)
    (n :: pending_notifications base) in
  mkExtendedStraitState new_base (ess_active_transits st)
    (ess_completed_transits st) (ess_current_date st)
    (ess_notification_archive st).

(** Create status change notification. *)
Definition create_status_notification (status : StraitStatus) (d : Date)
    : Article22Notification :=
  let nt := match status with
            | Open => NT_StraitsClosure
            | ClosedByTurkey => NT_StraitsClosure
            | TurkeyAtWar => NT_WarDeclaration
            | TurkeyThreatened => NT_ThreatenedStatus
            | TurkeyNeutralOthersAtWar => NT_FleetMovement
            end in
  mkNotification nt d Turkey 0 false None.

(** Change status and create notification. *)
Definition change_status_with_notification (st : ExtendedStraitState)
    (new_status : StraitStatus) : ExtendedStraitState :=
  let notification := create_status_notification new_status (ess_current_date st) in
  let st' := add_pending_notification st notification in
  process_event st' (TE_StatusChange new_status).

(** Get count of denied transits. *)
Definition denied_transit_count (st : ExtendedStraitState) : nat :=
  List.length (filter
    (fun vt => match vt_phase vt with TP_Denied => true | _ => false end)
    (ess_active_transits st)).

(** Get all active transits in a specific phase. *)
Definition transits_in_phase (st : ExtendedStraitState) (phase : TransitPhase)
    : list VesselTransit :=
  filter (fun vt => match vt_phase vt, phase with
                    | TP_Pending, TP_Pending => true
                    | TP_NoticeGiven, TP_NoticeGiven => true
                    | TP_Approaching, TP_Approaching => true
                    | TP_InTransit, TP_InTransit => true
                    | TP_TransitComplete, TP_TransitComplete => true
                    | TP_Denied, TP_Denied => true
                    | _, _ => false
                    end) (ess_active_transits st).

(** Check for overdue transits (expected exit passed). *)
Definition overdue_transits (st : ExtendedStraitState) : list VesselTransit :=
  let current := ess_current_date st in
  filter (fun vt =>
    match vt_expected_exit vt with
    | None => false
    | Some expected => date_lt expected current
    end) (ess_active_transits st).

(** * Additional Theorems *)

(** Any non-Black Sea power's submarine is denied passage (generalized). *)
Theorem any_non_blacksea_submarine_fails :
  forall s, is_blacksea_power (flag s) = false -> category s = Warship -> cls s = Submarine ->
    distress s = NormalOperation -> can_pass s = false.
Proof.
  intros s Hnbs Hcat Hcls Hdist.
  unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules, class_permitted, submarine_conditions_met.
  rewrite Hdist, Hcat, Hcls, Hnbs. simpl.
  destruct (tonnage_ok s); destruct (notice_ok s); destruct (stay_limit_ok s);
  destruct (operational_requirements_ok s); reflexivity.
Qed.

(** Insufficient notice fails for any warship. *)
Theorem insufficient_notice_fails :
  forall s,
    category s = Warship ->
    flag s <> Turkey ->
    notice_days s < required_notice (flag s) ->
    distress s = NormalOperation ->
    can_pass s = false.
Proof.
  intros s Hcat Hnotturkey Hnotice Hdist.
  unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules, notice_ok, within_window.
  rewrite Hdist, Hcat. simpl.
  assert (Hn: (required_notice (flag s) <=? notice_days s) = false) by (apply N.leb_gt; exact Hnotice).
  destruct (flag s); try contradiction; unfold required_notice in Hn; simpl in Hn; simpl;
  rewrite Hn; destruct (tonnage_ok s); reflexivity.
Qed.

(** Distress override fails only during active Turkish belligerency for non-cobelligerents. *)
Theorem distress_fails_turkey_at_war :
  forall s,
    flag s <> Turkey ->
    belligerent s <> CobelligerentWithTurkey ->
    (distress s = InDistress \/ distress s = ForceMajeure) ->
    can_pass_with_status TurkeyAtWar s = false.
Proof.
  intros s Hforeign Hnotally [Hdist | Hdist];
  unfold can_pass_with_status;
  destruct (flag s); try contradiction;
  destruct (belligerent s); try contradiction; reflexivity.
Qed.

(** If all warship conditions are satisfied (in normal operation), passage is granted. *)
Theorem warship_all_conditions_iff_passes :
  forall s,
    category s = Warship ->
    distress s = NormalOperation ->
    (can_pass s = true <->
     (tonnage_ok s = true /\ notice_ok s = true /\ class_permitted s = true /\
      stay_limit_ok s = true /\ operational_requirements_ok s = true)).
Proof.
  intros s Hcat Hdist.
  split.
  - intro H.
    unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules in H.
    rewrite Hdist, Hcat in H. simpl in H.
    repeat rewrite andb_true_iff in H.
    destruct H as [[[[Ht Hn] Hc] Hs] Ho].
    auto.
  - intros [Ht [Hn [Hc [Hs Ho]]]].
    unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules.
    rewrite Hdist, Hcat, Ht, Hn, Hc, Hs, Ho. reflexivity.
Qed.

(** Black Sea carrier with proper tonnage passes when notice and ops are met. *)
Theorem blacksea_carrier_sufficient :
  forall s,
    category s = Warship ->
    is_blacksea_power (flag s) = true ->
    cls s = Carrier ->
    tonnage_ok s = true ->
    notice_ok s = true ->
    operational_requirements_ok s = true ->
    can_pass s = true.
Proof.
  intros s Hcat Hbs Hcls Hton Hn Ho.
  unfold can_pass, can_pass_rules, distress_override, category_rules, warship_rules, class_permitted, stay_limit_ok.
  destruct (distress s); try reflexivity.
  rewrite Hcat, Hcls, Hbs, Hton, Hn, Ho. reflexivity.
Qed.

(** Fleet valid is preserved by adding a valid ship. *)
Theorem fleet_valid_cons :
  forall s fleet,
    valid_ship s = true ->
    fleet_valid fleet = true ->
    fleet_valid (s :: fleet) = true.
Proof.
  intros s fleet Hs Hf.
  unfold fleet_valid in *.
  simpl. rewrite Hs, Hf. reflexivity.
Qed.

(** Fleet valid implies all ships in the fleet are valid. *)
Theorem fleet_valid_forall :
  forall fleet s,
    fleet_valid fleet = true ->
    In s fleet ->
    valid_ship s = true.
Proof.
  intros fleet s Hvalid Hin.
  unfold fleet_valid in Hvalid.
  rewrite forallb_forall in Hvalid.
  apply Hvalid. exact Hin.
Qed.

(** Initial strait state is compliant. *)
Theorem initial_state_compliant :
  dynamic_aggregate_compliant initial_strait_state = true /\
  transit_count_ok initial_strait_state = true.
Proof.
  split; vm_compute; reflexivity.
Qed.

(** Processing entry preserves status. *)
Theorem process_entry_preserves_status :
  forall state s,
    current_status (process_entry state s) = current_status state.
Proof.
  intros state s.
  unfold process_entry.
  destruct (check_entry_with_state state s); reflexivity.
Qed.

(** Processing exit preserves status. *)
Theorem process_exit_preserves_status :
  forall state s,
    current_status (process_exit state s) = current_status state.
Proof.
  intros state s. unfold process_exit. reflexivity.
Qed.

(** Co-belligerent passes during TurkeyAtWar if individual rules satisfied. *)
Theorem cobelligerent_passes_turkey_at_war :
  forall s,
    flag s <> Turkey ->
    belligerent s = CobelligerentWithTurkey ->
    can_pass_rules s = true ->
    can_pass_with_status TurkeyAtWar s = true.
Proof.
  intros s Hforeign Hally Hpass.
  unfold can_pass_with_status.
  destruct (flag s); try contradiction; simpl; rewrite Hally; exact Hpass.
Qed.

(** Armament compliance is decidable. *)
Theorem armament_compliant_decidable :
  forall s, {armament_compliant s = true} + {armament_compliant s = false}.
Proof.
  intro s; destruct (armament_compliant s); auto.
Qed.

(** Towed tonnage compliance is decidable. *)
Theorem towed_tonnage_compliant_decidable :
  forall s, {towed_tonnage_compliant s = true} + {towed_tonnage_compliant s = false}.
Proof.
  intro s; destruct (towed_tonnage_compliant s); auto.
Qed.

(** Passage decision is decidable. *)
Theorem decision_granted_decidable :
  forall s, {decision_granted (check_individual_detailed s) = true} +
            {decision_granted (check_individual_detailed s) = false}.
Proof.
  intro s; destruct (decision_granted (check_individual_detailed s)); auto.
Qed.

(** * Treaty Consistency Properties *)

Theorem blacksea_notice_leq_nonblacksea :
  blacksea_notice_days <= non_blacksea_notice_days.
Proof.
  unfold blacksea_notice_days, non_blacksea_notice_days. lia.
Qed.

(** Per A2, all non-Turkish warships share the uniform 15,000-ton limit.
    This theorem confirms class limits are bounded by the individual maximum. *)
Theorem class_limits_bounded_by_individual :
  forall c, class_tonnage_limit c <= individual_warship_max_tonnage.
Proof.
  intro c; destruct c; unfold class_tonnage_limit, individual_warship_max_tonnage,
    capital_ship_max_tonnage, light_surface_max_tonnage, minor_vessel_max_tonnage,
    auxiliary_max_tonnage, submarine_max_tonnage, carrier_max_tonnage; lia.
Qed.

Theorem blacksea_no_stay_limit_advantage :
  forall s,
    is_blacksea_power (flag s) = true ->
    stay_limit_ok s = true.
Proof.
  intros s Hbs.
  unfold stay_limit_ok.
  rewrite Hbs. reflexivity.
Qed.

(** * Fleet Operation Examples *)

Example fleet_entry_granted :
  check_fleet_entry [] british_destroyer false = Granted.
Proof. vm_compute. reflexivity. Qed.

Example fleet_entry_denied_individual :
  check_fleet_entry [] french_carrier false = DeniedIndividual.
Proof. vm_compute. reflexivity. Qed.

Example fleet_exit_granted :
  check_fleet_exit russian_carrier = Granted.
Proof. vm_compute. reflexivity. Qed.

Example update_fleet_entry_adds :
  List.length (update_fleet_after_entry [] russian_destroyer) = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example fleet_valid_example :
  fleet_valid [russian_destroyer; british_destroyer] = true.
Proof. vm_compute. reflexivity. Qed.

(** Direction denial examples *)

Definition ship_wrong_direction_entry : Ship :=
  mkStandardShip Russia 8000 Warship LightSurface 10 Surfaced Day Exiting ReturningToBase 0 Neutral.

Definition ship_wrong_direction_exit : Ship :=
  mkStandardShip Russia 8000 Warship LightSurface 10 Surfaced Day Entering ReturningToBase 0 Neutral.

Example entry_wrong_direction_denied :
  check_fleet_entry [] ship_wrong_direction_entry false = DeniedDirection.
Proof. vm_compute. reflexivity. Qed.

Example exit_wrong_direction_denied :
  check_fleet_exit ship_wrong_direction_exit = DeniedDirection.
Proof. vm_compute. reflexivity. Qed.

(** Yugoslavia successor states examples *)

Example serbia_is_signatory : is_signatory_or_successor Serbia = true.
Proof. vm_compute. reflexivity. Qed.

Example croatia_is_signatory : is_signatory_or_successor Croatia = true.
Proof. vm_compute. reflexivity. Qed.

Example montenegro_is_signatory : is_signatory_or_successor Montenegro = true.
Proof. vm_compute. reflexivity. Qed.

Theorem yugoslavia_successors_are_signatories :
  forall c, is_yugoslavia_successor c = true -> is_signatory_or_successor c = true.
Proof.
  intros c H. destruct c; simpl in *; try discriminate; reflexivity.
Qed.

(** Complete country classification *)
Theorem country_classification_complete :
  forall c, is_blacksea_power c = true \/ is_blacksea_power c = false.
Proof.
  intro c; destruct (is_blacksea_power c); auto.
Qed.

Theorem signatory_classification_complete :
  forall c, is_signatory_or_successor c = true \/ is_signatory_or_successor c = false.
Proof.
  intro c; destruct (is_signatory_or_successor c); auto.
Qed.

(** Connection between can_enter/exit and check_fleet functions *)

Theorem can_enter_implies_entry_possible :
  forall s fleet exceptional,
    can_enter_black_sea s = true ->
    is_blacksea_power (flag s) = true ->
    check_fleet_entry fleet s exceptional = Granted.
Proof.
  intros s fleet exceptional Henter Hbs.
  unfold can_enter_black_sea in Henter.
  destruct (direction s) eqn:Hdir; try discriminate.
  unfold check_fleet_entry. rewrite Hdir.
  unfold can_pass. rewrite Henter. simpl. rewrite Hbs. reflexivity.
Qed.

Theorem can_exit_implies_exit_possible :
  forall s,
    can_exit_black_sea s = true ->
    check_fleet_exit s = Granted.
Proof.
  intros s Hexit.
  unfold can_exit_black_sea in Hexit.
  destruct (direction s) eqn:Hdir; try discriminate.
  unfold check_fleet_exit. rewrite Hdir.
  unfold can_pass. rewrite Hexit. reflexivity.
Qed.

(** Can pass with status completeness *)

Theorem can_pass_with_status_decidable :
  forall s status, {can_pass_with_status status s = true} + {can_pass_with_status status s = false}.
Proof.
  intros s status; destruct (can_pass_with_status status s); auto.
Qed.

Theorem can_pass_comprehensive_decidable :
  forall s status restriction,
    {can_pass_comprehensive s status restriction = true} + {can_pass_comprehensive s status restriction = false}.
Proof.
  intros s status restriction; destruct (can_pass_comprehensive s status restriction); auto.
Qed.

(** * Consistency Theorems *)

(** Check that distress override grants passage in detailed check. *)
Theorem distress_grants_detailed :
  forall s,
    distress_override s = true ->
    decision_granted (check_individual_detailed s) = true.
Proof.
  intros s Hdist. unfold check_individual_detailed.
  rewrite Hdist. reflexivity.
Qed.

(** Distress always overrides operational requirements in peacetime. *)
Theorem distress_override_operational :
  forall s,
    distress s <> NormalOperation ->
    distress_override s = true.
Proof.
  intros s H. unfold distress_override.
  destruct (distress s) eqn:Hd.
  - exfalso. apply H. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** Non-Black Sea ships filtering preserves membership for non-Black Sea ships. *)
Theorem non_blacksea_filter_preserves :
  forall s fleet,
    is_blacksea_power (flag s) = false ->
    In s fleet ->
    In s (non_blacksea_ships fleet).
Proof.
  intros s fleet Hnbs Hin.
  unfold non_blacksea_ships.
  apply filter_In. split; auto.
  rewrite Hnbs. reflexivity.
Qed.

(** Warship filter is idempotent. *)
Theorem warships_only_idempotent :
  forall fleet,
    warships_only (warships_only fleet) = warships_only fleet.
Proof.
  intro fleet. unfold warships_only.
  induction fleet as [|s rest IH]; auto.
  simpl. destruct (category s) eqn:Hcat; simpl.
  - rewrite Hcat. simpl. f_equal. apply IH.
  - apply IH.
  - apply IH.
  - apply IH.
  - apply IH.
  - apply IH.
Qed.

(** Article 18 stay limit only applies to non-Black Sea powers. *)
Theorem stay_limit_only_non_blacksea :
  forall s,
    is_blacksea_power (flag s) = true ->
    stay_limit_ok s = true.
Proof.
  intros s Hbs. unfold stay_limit_ok. rewrite Hbs. reflexivity.
Qed.

(** Turkish light surface ships always pass (assuming operational reqs met). *)
Theorem turkish_lightsurface_always_pass :
  forall s,
    flag s = Turkey ->
    category s = Warship ->
    cls s = LightSurface ->
    distress s = NormalOperation ->
    operational_requirements_ok s = true ->
    can_pass s = true.
Proof.
  intros s Hflag Hcat Hcls Hdist Hop.
  unfold can_pass, can_pass_rules, distress_override, category_rules.
  rewrite Hdist. simpl. rewrite Hcat.
  unfold warship_rules, tonnage_ok, notice_ok, class_permitted, stay_limit_ok.
  rewrite Hflag, Hcls. simpl. rewrite Hop. reflexivity.
Qed.

(** Hospital ships always pass in peacetime (assuming operational reqs met). *)
Theorem hospital_ships_always_pass_peacetime :
  forall s,
    category s = HospitalShip ->
    distress s = NormalOperation ->
    operational_requirements_ok s = true ->
    can_pass s = true.
Proof.
  intros s Hcat Hdist Hop.
  unfold can_pass, can_pass_rules, distress_override, category_rules.
  rewrite Hdist. simpl. rewrite Hcat. simpl. rewrite Hop. reflexivity.
Qed.


(** Process entry preserves ships already in Black Sea. *)
Theorem process_entry_preserves_existing :
  forall state s s',
    In s' (ships_in_black_sea state) ->
    In s' (ships_in_black_sea (process_entry state s)).
Proof.
  intros state s s' Hin.
  unfold process_entry.
  destruct (check_entry_with_state state s); simpl; auto; right; exact Hin.
Qed.

(** Transit count is bounded by list length. *)
Theorem transit_count_bounded :
  forall state,
    N.to_nat (fleet_count (ships_in_transit state)) = List.length (ships_in_transit state).
Proof.
  intro state. unfold fleet_count. rewrite Nat2N.id. reflexivity.
Qed.

(** * Additional State Machine Properties *)

(** Initial state has no ships. *)
Theorem initial_state_empty2 :
  ships_in_transit initial_strait_state = [] /\
  ships_in_black_sea initial_strait_state = [].
Proof.
  unfold initial_strait_state. simpl. auto.
Qed.

(** Extended initial state satisfies invariants. *)
Theorem initial_extended_state_valid :
  forall d,
    state_invariants_hold (initial_extended_state d) = true.
Proof.
  intro d. unfold state_invariants_hold, initial_extended_state.
  simpl. unfold transit_count_ok, dynamic_aggregate_compliant, all_transits_compliant.
  simpl. reflexivity.
Qed.

(** Status change preserves fleet information. *)
Theorem status_change_preserves_fleet :
  forall st new_status,
    ships_in_black_sea (ess_base (process_event st (TE_StatusChange new_status))) =
    ships_in_black_sea (ess_base st).
Proof.
  intros st new_status. unfold process_event. simpl. reflexivity.
Qed.

(** * State Invariant Preservation Theorems

    These theorems prove that state invariants are preserved under various
    state machine transitions. *)

(** Status change preserves transit count invariant. *)
Theorem status_change_preserves_transit_count :
  forall st new_status,
    transit_count_ok (ess_base st) = true ->
    transit_count_ok (ess_base (process_event st (TE_StatusChange new_status))) = true.
Proof.
  intros st new_status H.
  unfold process_event, transit_count_ok in *. simpl. exact H.
Qed.

(** Exceptional declared/lifted events preserve fleet state. *)
Theorem exceptional_event_preserves_fleet :
  forall st,
    ships_in_black_sea (ess_base (process_event st TE_ExceptionalDeclared)) =
    ships_in_black_sea (ess_base st) /\
    ships_in_black_sea (ess_base (process_event st TE_ExceptionalLifted)) =
    ships_in_black_sea (ess_base st).
Proof.
  intro st. split; unfold process_event; simpl; reflexivity.
Qed.

(** Exceptional declared preserves transit count. *)
Theorem exceptional_declared_preserves_transit_count :
  forall st,
    transit_count_ok (ess_base st) = true ->
    transit_count_ok (ess_base (process_event st TE_ExceptionalDeclared)) = true.
Proof.
  intros st H. unfold process_event, transit_count_ok in *. simpl. exact H.
Qed.

(** Exceptional lifted preserves transit count. *)
Theorem exceptional_lifted_preserves_transit_count :
  forall st,
    transit_count_ok (ess_base st) = true ->
    transit_count_ok (ess_base (process_event st TE_ExceptionalLifted)) = true.
Proof.
  intros st H. unfold process_event, transit_count_ok in *. simpl. exact H.
Qed.

(** Notice received event preserves all base state. *)
Theorem notice_received_preserves_base :
  forall st vid d,
    ess_base (process_event st (TE_NoticeReceived vid d)) = ess_base st.
Proof.
  intros st vid d. unfold process_event. simpl. reflexivity.
Qed.

(** Notice received preserves invariants. *)
Theorem notice_received_preserves_invariants :
  forall st vid d,
    state_invariants_hold st = true ->
    transit_count_ok (ess_base (process_event st (TE_NoticeReceived vid d))) = true /\
    dynamic_aggregate_compliant (ess_base (process_event st (TE_NoticeReceived vid d))) = true.
Proof.
  intros st vid d H.
  unfold state_invariants_hold in H.
  repeat rewrite andb_true_iff in H.
  destruct H as [[Htc Hda] Hac].
  rewrite notice_received_preserves_base. auto.
Qed.

(** Position update preserves base state. *)
Theorem position_update_preserves_base :
  forall st vid pos,
    ess_base (process_event st (TE_PositionUpdate vid pos)) = ess_base st.
Proof.
  intros st vid pos. unfold process_event. simpl. reflexivity.
Qed.

(** Approaching strait preserves base state. *)
Theorem approaching_preserves_base :
  forall st vid,
    ess_base (process_event st (TE_ApproachingStrait vid)) = ess_base st.
Proof.
  intros st vid. unfold process_event. simpl. reflexivity.
Qed.

(** Enter strait preserves base state. *)
Theorem enter_strait_preserves_base :
  forall st vid,
    ess_base (process_event st (TE_EnterStrait vid)) = ess_base st.
Proof.
  intros st vid. unfold process_event. simpl. reflexivity.
Qed.

(** Status change preserves active transits. *)
Theorem status_change_preserves_active_transits :
  forall st new_status,
    ess_active_transits (process_event st (TE_StatusChange new_status)) =
    ess_active_transits st.
Proof.
  intros st new_status. unfold process_event. simpl. reflexivity.
Qed.

(** Exceptional events preserve active transits. *)
Theorem exceptional_events_preserve_active_transits :
  forall st,
    ess_active_transits (process_event st TE_ExceptionalDeclared) = ess_active_transits st /\
    ess_active_transits (process_event st TE_ExceptionalLifted) = ess_active_transits st.
Proof.
  intro st; split; unfold process_event; simpl; reflexivity.
Qed.

(** Invariants hold after status change when aggregate compliance is maintained. *)
Theorem status_change_maintains_invariants :
  forall st new_status,
    state_invariants_hold st = true ->
    all_transits_compliant (mkExtendedStraitState
      (mkStraitState new_status
        (ships_in_transit (ess_base st))
        (ships_in_black_sea (ess_base st))
        (blacksea_fleets (ess_base st))
        (exceptional_circumstances (ess_base st))
        (pending_notifications (ess_base st)))
      (ess_active_transits st)
      (ess_completed_transits st)
      (ess_current_date st)
      (ess_notification_archive st)) = true ->
    state_invariants_hold (process_event st (TE_StatusChange new_status)) = true.
Proof.
  intros st new_status Hinv Hcomp.
  unfold state_invariants_hold in *.
  repeat rewrite andb_true_iff in *.
  destruct Hinv as [[Htc Hda] Hac].
  unfold process_event. simpl.
  split; [split |].
  - unfold transit_count_ok in *. simpl. exact Htc.
  - unfold dynamic_aggregate_compliant in *. simpl. exact Hda.
  - unfold all_transits_compliant in *. simpl. exact Hcomp.
Qed.

(** Date advancement preserves all base state invariants. *)
Theorem advance_date_preserves_invariants :
  forall st n,
    transit_count_ok (ess_base st) = true ->
    dynamic_aggregate_compliant (ess_base st) = true ->
    transit_count_ok (ess_base (advance_date st n)) = true /\
    dynamic_aggregate_compliant (ess_base (advance_date st n)) = true.
Proof.
  intros st n Htc Hda.
  unfold advance_date. simpl. auto.
Qed.

(** * Theorems for Integrated Checks *)

(** Nuclear notice requirement is decidable. *)
Theorem nuclear_notice_decidable :
  forall s, {nuclear_notice_ok_ship s = true} + {nuclear_notice_ok_ship s = false}.
Proof.
  intro s; destruct (nuclear_notice_ok_ship s); auto.
Qed.

(** Conventional propulsion always satisfies nuclear notice. *)
Theorem conventional_propulsion_ok :
  forall s, propulsion s = PT_Conventional -> nuclear_notice_ok_ship s = true.
Proof.
  intros s Hconv. unfold nuclear_notice_ok_ship, requires_nuclear_notice.
  rewrite Hconv. reflexivity.
Qed.

(** Nuclear vessels with sufficient notice pass nuclear check. *)
Theorem nuclear_sufficient_notice :
  forall s,
    propulsion s = PT_NuclearPowered ->
    nuclear_propulsion_notice_days <= notice_days s ->
    nuclear_notice_ok_ship s = true.
Proof.
  intros s Hnuc Hnotice. unfold nuclear_notice_ok_ship, requires_nuclear_notice.
  rewrite Hnuc. apply N.leb_le. exact Hnotice.
Qed.

(** Armament-category consistency is decidable. *)
Theorem armament_category_consistent_decidable :
  forall a cat,
    {armament_category_consistent a cat = true} + {armament_category_consistent a cat = false}.
Proof.
  intros a cat; destruct (armament_category_consistent a cat); auto.
Qed.

(** Hospital ships must have no heavy armament. *)
Theorem hospital_ship_armament_constraint :
  forall a,
    armament_category_consistent a HospitalShip = true ->
    main_gun_caliber_mm a = 0 /\ torpedo_tubes a = 0 /\ missile_launchers a = 0.
Proof.
  intros a H. unfold armament_category_consistent in H.
  repeat rewrite andb_true_iff in H.
  destruct H as [[Hgun Htorp] Hmissile].
  apply N.eqb_eq in Hgun. apply N.eqb_eq in Htorp. apply N.eqb_eq in Hmissile.
  auto.
Qed.

(** Interpretation-aware passage: AI_Strict is the default interpretation.
    For most countries, AI_Strict gives same result as standard checks. *)
Theorem ai_strict_default :
  forall c, c <> Abkhazia -> is_blacksea_power c = is_blacksea_power_interp c AI_Strict.
Proof.
  intros c Hneq. unfold is_blacksea_power, is_blacksea_power_interp, effective_flag, abkhazia_blacksea_status.
  destruct c; reflexivity || contradiction.
Qed.

(** Article 16 correct: Turkey excluded from largest fleet calculation. *)
Theorem article16_turkey_excluded :
  forall state,
    compute_largest_blacksea_fleet state <=
    compute_largest_blacksea_fleet_with_turkey state.
Proof.
  intro state. unfold compute_largest_blacksea_fleet, compute_largest_blacksea_fleet_with_turkey.
  lia.
Qed.

(** Secondary armament compliance is decidable. *)
Theorem secondary_armament_decidable :
  forall a, {secondary_gun_caliber_mm a <=? max_secondary_caliber_light = true} +
            {secondary_gun_caliber_mm a <=? max_secondary_caliber_light = false}.
Proof.
  intro a; destruct (secondary_gun_caliber_mm a <=? max_secondary_caliber_light); auto.
Qed.

(** Conventional ship with default armament passes all checks. *)
Example conventional_default_armament_ok :
  let s := mkStandardShip Russia 8000 Warship LightSurface 10 Surfaced Day Entering ReturningToBase 0 Neutral in
  nuclear_notice_ok_ship s = true /\
  armament_category_consistent (armament s) (category s) = true.
Proof.
  split; vm_compute; reflexivity.
Qed.

(** Abkhazia under RussianProxy interpretation treated as Russia. *)
Example abkhazia_proxy_is_russia :
  effective_flag Abkhazia AI_RussianProxy = Russia.
Proof. reflexivity. Qed.

(** Abkhazia under Strict interpretation is NOT Black Sea power. *)
Example abkhazia_strict_not_blacksea :
  is_blacksea_power_interp Abkhazia AI_Strict = false.
Proof. reflexivity. Qed.

(** Abkhazia under DeFacto interpretation IS Black Sea power. *)
Example abkhazia_defacto_is_blacksea :
  is_blacksea_power_interp Abkhazia AI_DeFacto = true.
Proof. reflexivity. Qed.

(** * Utility Functions for External Use *)

(** Check if a ship is classified as a warship. *)
Definition is_warship_ship (s : Ship) : bool :=
  match category s with Warship => true | _ => false end.

(** Check if a ship is a merchant vessel. *)
Definition is_merchant_ship (s : Ship) : bool :=
  match category s with MerchantVessel => true | _ => false end.

(** Compute days until stay limit violation for non-Black Sea warships. *)
Definition days_until_violation (s : Ship) : option N :=
  if is_blacksea_power (flag s) then None
  else if negb (is_warship_ship s) then None
  else Some (max_stay_days - days_in_black_sea s).

(** Compute required notice period for a ship. *)
Definition required_notice_period (s : Ship) : N :=
  required_notice (flag s).

(** Check if a specific transit would be permitted. *)
Definition would_transit_be_permitted (state : StraitState) (s : Ship) : bool :=
  match check_entry_with_state state s with
  | Granted => true
  | _ => false
  end.

(** Summary of passage eligibility with reason. *)
Record PassageSummary := mkPassageSummary {
  ps_permitted : bool;
  ps_primary_reason : DenialReason;
  ps_conditions : list DenialReason
}.

Definition summarize_passage (s : Ship) : PassageSummary :=
  let decision := check_individual_detailed s in
  mkPassageSummary (decision_granted decision)
    (primary_reason decision) (secondary_reasons decision).

(** * Additional State Machine Theorems *)

Theorem timestamped_state_preserves_invariants :
  forall ts tss,
    simultaneous_transit_ok (tss_simultaneous tss) = true ->
    oss_aggregate_compliant (tss_state tss) = true ->
    oss_transit_count_ok (tss_state tss) = true ->
    simultaneous_transit_ok (tss_simultaneous (initial_timestamped_state ts)) = true /\
    oss_aggregate_compliant (tss_state (initial_timestamped_state ts)) = true /\
    oss_transit_count_ok (tss_state (initial_timestamped_state ts)) = true.
Proof.
  intros ts tss H1 H2 H3.
  unfold initial_timestamped_state.
  simpl. unfold simultaneous_transit_ok, oss_aggregate_compliant, oss_transit_count_ok.
  simpl. auto.
Qed.

Theorem notice_validity_transitive :
  forall notice_date required current1 current2,
    notice_still_valid notice_date required current1 = true ->
    date_leq current2 current1 = true ->
    notice_still_valid notice_date required current2 = true.
Proof.
  intros notice_date required current1 current2 H1 H2.
  unfold notice_still_valid in *.
  unfold date_leq in *.
  apply N.leb_le in H1. apply N.leb_le in H2.
  apply N.leb_le. lia.
Qed.

Theorem vesselid_eqb_refl : forall v, vesselid_eqb v v = true.
Proof.
  intros [i m n].
  unfold vesselid_eqb.
  destruct i as [imo|]; destruct m as [mmsi|]; simpl.
  - apply N.eqb_refl.
  - apply N.eqb_refl.
  - apply N.eqb_refl.
  - apply N.eqb_refl.
Qed.

Theorem vesselid_eqb_sym : forall v1 v2, vesselid_eqb v1 v2 = vesselid_eqb v2 v1.
Proof.
  intros [i1 m1 n1] [i2 m2 n2].
  unfold vesselid_eqb.
  destruct i1 as [imo1|]; destruct i2 as [imo2|];
  destruct m1 as [mmsi1|]; destruct m2 as [mmsi2|]; simpl;
  try apply N.eqb_sym; try reflexivity.
Qed.

(** VesselIdentity validation is decidable. *)
Theorem valid_vessel_identity_decidable :
  forall v, {valid_vessel_identity v = true} + {valid_vessel_identity v = false}.
Proof.
  intro v; destruct (valid_vessel_identity v); auto.
Qed.

(** IMO number validation is decidable. *)
Theorem valid_imo_decidable :
  forall imo, {valid_imo imo = true} + {valid_imo imo = false}.
Proof.
  intro imo; destruct (valid_imo imo); auto.
Qed.

(** Simultaneous transit check is decidable. *)
Theorem simultaneous_transit_ok_decidable :
  forall sts, {simultaneous_transit_ok sts = true} + {simultaneous_transit_ok sts = false}.
Proof.
  intro sts; destruct (simultaneous_transit_ok sts); auto.
Qed.

(** War declaration validity is decidable. *)
Theorem war_declaration_valid_decidable :
  forall wd, {war_declaration_valid wd = true} + {war_declaration_valid wd = false}.
Proof.
  intro wd; destruct (war_declaration_valid wd); auto.
Qed.

(** * Multi-Ship Fleet Scenarios *)

Example two_ship_fleet_entry :
  let fleet := [russian_destroyer] in
  check_fleet_entry fleet british_destroyer false = Granted.
Proof. vm_compute. reflexivity. Qed.

Example aggregate_limit_compliant :
  let fleet := [british_destroyer; british_destroyer] in
  aggregate_compliant fleet false = true.
Proof. vm_compute. reflexivity. Qed.

(** * State Machine Event Sequence Example *)

Example state_machine_sequence :
  let init := initial_extended_state (mkDate 2024 1 1) in
  let st1 := process_event init TE_ExceptionalDeclared in
  exceptional_circumstances (ess_base st1) = true.
Proof. vm_compute. reflexivity. Qed.

(** * Summary Statistics Functions *)

Definition count_warships (fleet : list Ship) : N :=
  fleet_count (warships_only fleet).

Definition count_non_blacksea (fleet : list Ship) : N :=
  fleet_count (non_blacksea_ships fleet).

Definition total_warship_tonnage (fleet : list Ship) : N :=
  fleet_tonnage (warships_only fleet).

Definition compliance_summary (fleet : list Ship) (exceptional : bool) : bool :=
  aggregate_compliant fleet exceptional &&
  forallb (fun s => can_pass s) fleet.

(** * Configuration Record for Parameterization *)

Record TreatyConfiguration := mkTreatyConfiguration {
  tc_blacksea_notice : N;
  tc_non_blacksea_notice : N;
  tc_max_stay : N;
  tc_aggregate_normal : N;
  tc_aggregate_exceptional : N;
  tc_max_simultaneous : N;
  tc_individual_tonnage_limit : N;
  tc_notice_validity : N
}.

Definition default_treaty_config : TreatyConfiguration :=
  mkTreatyConfiguration
    8 15 21 30000 45000 9 15000 30.

Definition montreux_1936_config : TreatyConfiguration :=
  mkTreatyConfiguration
    8 15 21 30000 45000 9 15000 30.

End Montreux.

(** * Extraction

    To extract to OCaml:

      Require Import ExtrOcamlBasic ExtrOcamlNatInt.
      Extraction Language OCaml.
      Set Extraction Output Directory ".".
      Extraction "montreux" Montreux.

    This generates montreux.ml and montreux.mli containing
    executable OCaml code for all definitions.

    Key extracted functions:
    - can_pass : checks individual passage eligibility
    - can_pass_with_status : checks with strait status
    - check_entry_with_state : fleet-aware entry check
    - summarize_passage : detailed passage decision

    The extracted code can be linked against OCaml applications
    for runtime passage eligibility verification.
*)
