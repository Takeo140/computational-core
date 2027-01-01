/-
  Global All-Satellite Communication Network (`GlobalSatNet`)

  Lean 4 core only (no Mathlib dependency). Zero `sorry`.
  Models a hypothetical global network where satellite communications
  (Direct-to-Cell radio + optical Inter-Satellite Links, ISL) carry 100%
  of global traffic with zero submarine-cable links.

  Key guarantees:
    1. Structural elimination of cable links (`all_satellite_no_cable`)
    2. Single-link outage survival via link-disjoint primary/backup routes
       (`disjoint_routes_survive_single_failure`)
    3. Hop-by-hop packet forwarding preserves payload and parity integrity
       while strictly decrementing TTL (`forwardHop_preserves_integrity`,
       `forwardHop_ttl_decreases`)
    4. Bottleneck capacity verification for global demand
       (`route_handles_demand_iff_all_hops`)
-/

namespace GlobalSatNet

/-! ## Link & Constellation Architecture -/

inductive LinkKind where
  | islLaser    -- Optical inter-satellite link (LEO ↔ LEO)
  | d2cRadio    -- Direct-to-Cell RF link (LEO ↔ smartphone/terminal)
  | legacyCable -- Submarine/terrestrial cable (disallowed in all-sat mode)
  deriving Repr, DecidableEq, Inhabited

def isSatelliteKind : LinkKind → Bool
  | .islLaser => true
  | .d2cRadio => true
  | .legacyCable => false

structure SatLink where
  linkId     : Nat
  src        : Nat
  dst        : Nat
  kind       : LinkKind
  capacityMb : Nat   -- Mbps available on this link
  latencyMs  : Nat   -- One-way propagation + processing delay (ms)
  active     : Bool
  deriving Repr, DecidableEq, Inhabited

structure SatNetwork where
  links        : List SatLink
  globalDemand : Nat -- Aggregate traffic demand (Mbps)
  deriving Repr, DecidableEq, Inhabited

/-- Every link in the network is exclusively satellite (`islLaser` or `d2cRadio`). -/
def isAllSatelliteNetwork (net : SatNetwork) : Bool :=
  net.links.all (fun l => isSatelliteKind l.kind)

/-- Total active capacity across all satellite links in the network. -/
def totalSatelliteCapacity : List SatLink → Nat
  | [] => 0
  | l :: rest =>
      (if l.active && isSatelliteKind l.kind then l.capacityMb else 0) +
      totalSatelliteCapacity rest

def meetsGlobalDemand (net : SatNetwork) : Bool :=
  decide (net.globalDemand ≤ totalSatelliteCapacity net.links)

/-! ## Routing, Redundancy & Failure Survival -/

abbrev Route := List SatLink

def routeLatencyMs : Route → Nat
  | [] => 0
  | l :: rest => l.latencyMs + routeLatencyMs rest

def routeHandlesDemand (r : Route) (demand : Nat) : Bool :=
  r.all (fun l => l.active && isSatelliteKind l.kind && decide (demand ≤ l.capacityMb))

def routeAvoidsLink (r : Route) (failedId : Nat) : Bool :=
  r.all (fun l => decide (l.linkId ≠ failedId))

def hasLinkId (r : Route) (id : Nat) : Bool :=
  r.any (fun l => decide (l.linkId = id))

/-- Two routes are link-disjoint if they share no `linkId`. -/
def disjointRoutes (r1 r2 : Route) : Bool :=
  r1.all (fun l => !hasLinkId r2 l.linkId)

/-- Disable a single link by `linkId`. -/
def failLink (l : SatLink) (failedId : Nat) : SatLink :=
  if l.linkId = failedId then { l with active := false } else l

def failLinkInRoute (r : Route) (failedId : Nat) : Route :=
  r.map (fun l => failLink l failedId)

/-! ## Packet Integrity Across Multi-Hop Satellite Forwarding -/

def computeParity (payload : BitVec 32) : BitVec 8 :=
  let b0 : BitVec 8 := payload.truncate 8
  let b1 : BitVec 8 := (payload >>> 8).truncate 8
  let b2 : BitVec 8 := (payload >>> 16).truncate 8
  let b3 : BitVec 8 := (payload >>> 24).truncate 8
  b0 ^^^ b1 ^^^ b2 ^^^ b3

structure SatPacket where
  src     : Nat
  dst     : Nat
  ttl     : Nat
  payload : BitVec 32
  parity  : BitVec 8
  deriving Repr, DecidableEq, Inhabited

def makePacket (src dst ttl : Nat) (payload : BitVec 32) : SatPacket :=
  { src := src, dst := dst, ttl := ttl, payload := payload, parity := computeParity payload }

def verifyPacket (p : SatPacket) : Bool :=
  computeParity p.payload == p.parity

def forwardHop (p : SatPacket) : Option SatPacket :=
  match p.ttl with
  | 0     => none
  | t + 1 => some { p with ttl := t }

/-! ## Core Theorems (Lean 4 Core Only, Zero `sorry`) -/

/-- In an all-satellite network, zero submarine/legacy cables exist. -/
theorem all_satellite_no_cable (net : SatNetwork)
    (hall : isAllSatelliteNetwork net = true)
    (l : SatLink) (hmem : l ∈ net.links) :
    l.kind ≠ .legacyCable := by
  unfold isAllSatelliteNetwork at hall
  rw [List.all_eq_true] at hall
  have hk : isSatelliteKind l.kind = true := hall l hmem
  intro hcab
  rw [hcab] at hk
  simp [isSatelliteKind] at hk

/-- A route handles `demand` iff every hop is active, satellite-based, and has enough capacity. -/
theorem route_handles_demand_iff_all_hops (r : Route) (demand : Nat) :
    routeHandlesDemand r demand = true ↔
      ∀ l ∈ r, l.active = true ∧ isSatelliteKind l.kind = true ∧ demand ≤ l.capacityMb := by
  unfold routeHandlesDemand
  rw [List.all_eq_true]
  constructor
  · intro h l hl
    have hl' := h l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hl'
    exact ⟨hl'.1.1, hl'.1.2, hl'.2⟩
  · intro h l hl
    obtain ⟨ha, hk, hc⟩ := h l hl
    simp [ha, hk, hc]

/-- If a route avoids `failedId`, failing `failedId` leaves every hop in the route unchanged. -/
theorem failLinkInRoute_avoids_eq (r : Route) (failedId : Nat)
    (havoid : routeAvoidsLink r failedId = true) :
    failLinkInRoute r failedId = r := by
  unfold routeAvoidsLink at havoid
  rw [List.all_eq_true] at havoid
  unfold failLinkInRoute
  induction r with
  | nil => rfl
  | cons l rest ih =>
      have hhead : l.linkId ≠ failedId := by
        have := havoid l (List.mem_cons_self ..)
        simpa using this
      have htail : failLinkInRoute rest failedId = rest :=
        ih (fun x hx => havoid x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, failLink, hhead, ↓reduceIte, List.cons.injEq, true_and]
      exact htail

/-- Disjoint route resilience:
    given two link-disjoint routes `r1` and `r2`, no single link failure
    can hit both routes; at least one remains completely intact. -/
theorem disjoint_routes_survive_single_failure (r1 r2 : Route) (failedId : Nat)
    (hdisj : disjointRoutes r1 r2 = true) :
    failLinkInRoute r1 failedId = r1 ∨ failLinkInRoute r2 failedId = r2 := by
  by_cases h1 : hasLinkId r1 failedId = true
  · right
    apply failLinkInRoute_avoids_eq
    unfold routeAvoidsLink
    rw [List.all_eq_true]
    intro l2 hl2
    simp only [decide_eq_true_eq]
    intro heq
    unfold hasLinkId at h1
    rw [List.any_eq_true] at h1
    obtain ⟨l1, hl1, hid1⟩ := h1
    simp only [decide_eq_true_eq] at hid1
    unfold disjointRoutes at hdisj
    rw [List.all_eq_true] at hdisj
    have hnot := hdisj l1 hl1
    simp only [Bool.not_eq_true'] at hnot
    have hhas : hasLinkId r2 l1.linkId = true := by
      unfold hasLinkId
      rw [List.any_eq_true]
      refine ⟨l2, hl2, ?_⟩
      simp [heq, hid1]
    rw [hhas] at hnot
    exact Bool.noConfusion hnot
  · left
    apply failLinkInRoute_avoids_eq
    unfold routeAvoidsLink
    rw [List.all_eq_true]
    intro l1 hl1
    simp only [decide_eq_true_eq]
    intro heq
    apply h1
    unfold hasLinkId
    rw [List.any_eq_true]
    exact ⟨l1, hl1, by simp [heq]⟩

/-- Forwarding decrements TTL by exactly 1. -/
theorem forwardHop_ttl_decreases (p p' : SatPacket) (h : forwardHop p = some p') :
    p'.ttl + 1 = p.ttl := by
  unfold forwardHop at h
  cases ht : p.ttl with
  | zero => simp [ht] at h
  | succ t =>
      simp only [ht, Option.some.injEq] at h
      subst h
      rfl

/-- Forwarding preserves payload and parity verification. -/
theorem forwardHop_preserves_integrity (p p' : SatPacket)
    (hver : verifyPacket p = true) (h : forwardHop p = some p') :
    p'.payload = p.payload ∧ verifyPacket p' = true := by
  unfold forwardHop at h
  cases ht : p.ttl with
  | zero => simp [ht] at h
  | succ t =>
      simp only [ht, Option.some.injEq] at h
      subst h
      exact ⟨rfl, hver⟩

/-! ## Concrete Verified Global All-Satellite Mesh Example -/

def lD2CUp   : SatLink := { linkId := 1, src := 100, dst := 1,   kind := .d2cRadio, capacityMb := 100,  latencyMs := 4, active := true }
def lISL1    : SatLink := { linkId := 2, src := 1,   dst := 2,   kind := .islLaser, capacityMb := 5000, latencyMs := 12, active := true }
def lISL2    : SatLink := { linkId := 3, src := 2,   dst := 3,   kind := .islLaser, capacityMb := 5000, latencyMs := 12, active := true }
def lD2CDown : SatLink := { linkId := 4, src := 3,   dst := 200, kind := .d2cRadio, capacityMb := 100,  latencyMs := 4, active := true }

def lBkpUp   : SatLink := { linkId := 11, src := 100, dst := 4,   kind := .d2cRadio, capacityMb := 100,  latencyMs := 6, active := true }
def lBkpISL  : SatLink := { linkId := 12, src := 4,   dst := 5,   kind := .islLaser, capacityMb := 5000, latencyMs := 18, active := true }
def lBkpDown : SatLink := { linkId := 13, src := 5,   dst := 200, kind := .d2cRadio, capacityMb := 100,  latencyMs := 6, active := true }

def primaryRoute : Route := [lD2CUp, lISL1, lISL2, lD2CDown]
def backupRoute  : Route := [lBkpUp, lBkpISL, lBkpDown]

def sampleGlobalNet : SatNetwork :=
  { links := primaryRoute ++ backupRoute
    globalDemand := 10000 }

theorem sample_is_all_satellite :
    isAllSatelliteNetwork sampleGlobalNet = true := by
  decide

theorem sample_meets_global_demand :
    meetsGlobalDemand sampleGlobalNet = true := by
  decide

theorem sample_routes_disjoint :
    disjointRoutes primaryRoute backupRoute = true := by
  decide

theorem sample_primary_handles_50mbps :
    routeHandlesDemand primaryRoute 50 = true := by
  decide

theorem sample_primary_latency :
    routeLatencyMs primaryRoute = 32 := by
  decide

theorem sample_packet_multi_hop_valid :
    verifyPacket (makePacket 100 200 8 0x12345678#32) = true := by
  decide

end GlobalSatNet
