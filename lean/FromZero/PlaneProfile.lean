-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlaneLoss
public import FromZero.MeanIntervals
public import ExactHubbard.HeatInvariant
public import WeakExchange.EmptyPrice
public import WeakExchange.CollarSum
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Restore Absorb Coherent CellSurface FixedU.Marginal
open FromZero FromZero.Labels FromZero.Leaf FromZero.Patch
open HubbardCoexistence.Phys.Plaquette
open Exterior (smallCosts smallKinetic)
open WeakExchange.Outside (weightedKinetic weightedOccupation)
variable {L n p r : ℕ} [NeZero L] (G : Layout .d2 L) {s : G.Record}
    {C C₀ b w ς ζ τ η C₂ U ε x : ℝ}
    {ψ : Vec .d2 L} {g : TJConf (V .d2 L) → ℝ}
open Outside (enlargedCorners lossRegion)
variable {l : ℕ} {μ δ c₅ : ℝ} {W : Window} {T : SpinTable .d2 L}
  {D : Cells .d2 L (polaronR .d2 U) w} {a : V .d2 L} {P : Recorded .d2 L n}
variable {ι : Type} [Fintype ι] {F : Heat.Family ι .d2 L} {R : ℝ}
  {t : Draw .d2 G.q} {β : Sites .d2 L → ℝ}

/-- The first cap includes the five-cube kinetic excess. The second cap
is applied to each measured pair before averaging. -/
def planePhysicalFee (R C₂ : ℝ) (F : Heat.Family ι .d2 L)
    (β : Sites .d2 L → ℝ) (a : Sites .d2 L) :=
  β a + max 0 (Heat.fiveEnergy .d2 R G.q F a - C₂ * ((G.q:ℝ)/R)^2)

def planeProfile (D : Cells .d2 L R w) (W : Window) (η C₂ : ℝ)
    (F : Heat.Family ι .d2 L) (β : Sites .d2 L → ℝ)
    (T : SpinTable .d2 L) (Y : Region .d2 L) :=
  D.pairedCharge W T.ν (fun i => (T.row i).cut Y) η C₂ G.q (G.planePhysicalFee R C₂ F β)

lemma planar_fee_nonneg (hb : ∀ a, 0 ≤ β a) (C₂ R : ℝ) (F : Heat.Family ι .d2 L)
    (a : Sites .d2 L) : 0 ≤ G.planePhysicalFee R C₂ F β a :=
  add_nonneg (hb a) (le_max_left _ _)

lemma planar_profile_bounds {D : Cells .d2 L R w} {Y : Region .d2 L}
    (hR : 0 < R) (hb : ∀ a, 0 ≤ β a) (a : Sites .d2 L) :
    G.planeProfile D W η C₂ F β T Y a ∈ Set.Icc (0:ℝ) (2*((G.q:ℝ)/R)^2) :=
  D.paired_bounds hR W _ _ _ _ _ _ a (G.planar_fee_nonneg hb _ _ _ _)

lemma planar_profile_cap {D : Cells .d2 L R w} {Y : Region .d2 L}
    (hR : 0 < R) (a : Sites .d2 L) :
    min (G.planePhysicalFee R C₂ F β a) (((G.q:ℝ)/R)^2) ≤ G.planeProfile D W η C₂ F β T Y a :=
  le_add_of_nonneg_right (T.ν.mean_nonneg fun i => le_min (D.charge_nonneg _ _ _ _ _ _) (by positivity))

def PlanarBoundaryFull (s : G.Record) (r : ℕ) (b R : ℝ) (T : SpinTable .d2 L) :=
  ∀ i, 0 < T.ν.weight i → ∀ a ∈ boundaryCubes G s r,
    1-b ≤ cubeOcc (T.row i).raw G.grid R a

lemma planar_boundary_full (hu : 0 < U) (hs : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : s ∈ FromZero.Labels.leaves G) (ho : Supported G U b c₅ s ψ)
    {h : ℕ} (hh : h ≤ torusSites .d2 L) (hψ : ψ ∈ sectorH .d2 L h) (hn : ‖ψ‖ = 1)
    (u : Draw .d2 G.q)
    (hmatch : Condition.Matches (original (d := .d2) ψ hn)
      (vacanciesAfter (voidSide G s u)) T.ν (spinPost T))
    (hr : 10 ≤ r) (hM : r+10 ≤ G.M) :
    G.PlanarBoundaryFull s r b (polaronR .d2 U) T := by
  intro i hi a ha
  have hz : a ∈ eligible G s := by rw [eligible_eq]; exact dense_band hr hM s ha
  exact (full_measured hu hs hb ht hh hψ ho hz hmatch i hi).1

end ExactHubbard.Layout
