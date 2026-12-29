-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PlaneTest
public import FromZero.PlaneUpper
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

namespace PlanarCost
open MeasureTheory WeakExchange.CellSurface WeakExchange.JointState
open SquareTJ SquareTJ.Statements2D GlueAverage GluePrice
open FixedU.Marginal
variable {L p p₁ q l l₁ kc n : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
    {w θ ς ζ τ η C₂ C c₀ a c b E F G m B : ℝ}
    {W : Window} {O : Region .d2 L}
    {f : Family (Fin n) L} {Q : Sites .d2 L}

open Join Restore FromZero.Patch
variable {e d v σ C₀ U ε x y μ ξ cT cp δ C₁ Cw r : ℝ}
    {D : WeakExchange.Grid .d2 L q}
    {K : Cells .d2 L (polaronR .d2 U) w}
    {T : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ}

set_option maxHeartbeats 3600000 in
theorem planar_comparison {D₀ : FromZero.Setup} {Z : FromZero.Potential .d2 L}
    (A : HighData D₀ Z U b m σ e (shellLimit .d2 w) y)
    (hq : 2 ≤ q)
    (H : RefSetup D W K (kappaConst .d2) μ τ η cT c₀ d δ e ξ (2*loadCeiling .d2) v)
    (M : RefMesh L p l q W (polaronR .d2 U) μ τ w η cT c₀ d δ e)
    (M' : RefMesh L p₁ l₁ q W (polaronR .d2 U) μ τ w η cT c₀ d δ e)
    (hcb : Absorb.CubeBudget D W (fun _ : Unit => K) μ η C₂ b cT cp c₀ ξ T)
    (hb : 0 < b) (hv : 0 ≤ v) (hv' : v ≤ b*rhoStarConst .d2)
    (hη : 2*η ≤ b*rhoStarConst .d2) (hfee : 2*Cw*v ≤ 1/w) (hy : y ≤ x/2)
    (hw : 24 ≤ w) (hr : 2 ≤ polaronR .d2 U) (hr' : CrudeApply.occR .d2 ≤ polaronR .d2 U)
    (hs : 1000*w ≤ (q:ℝ)/polaronR .d2 U) (hsmall : (l:ℝ) ≤ polaronR .d2 U)
    (hwall : 2 * walls .d2 D₀.C₀ (highWall .d2 D₀) * w ≤ polaronR .d2 U)
    (hz : ζ = (1/100)/w) (ha : 0 ≤ a) (hc : 0 ≤ c) (hrate : 0 ≤ r)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hF : 0 ≤ F) (hG : 0 ≤ G) (h₂ : 0 ≤ C₂)
    (hprice : Rates C₁ Cw a c r (loadCeiling .d2) C C₂ w (1/100) ζ E F G)
    (hav : AtSum L l q kc hq D₀ (polaronR .d2 U) w ς ζ θ a c r σ)
    (hstrip : ∀ Y : Region .d2 L, EitherSurface (polaronR .d2 U) w q Y →
       ∀ Q ∈ corners .d2 L q, ∀ {j : ℕ} (f : Family (Fin j) L), nsq f = 1 →
       StripPrice hq p p₁ l l₁ kc W ς ζ (polaronR .d2 U) C Y Q f)
    (hlab : ∀ Y : Region .d2 L, EitherSurface (polaronR .d2 U) w q Y →
       (∀ u : Placement L q p l, (snap Y u).Nonempty) →
       ∀ Q ∈ corners .d2 L q, ∀ {j : ℕ} (f : Family (Fin j) L), nsq f = 1 →
       LabelPrice hq p l K τ η θ E F G Y Q f) :
    SquareComparison Z U m b (surfaceHead C₁) (surfaceTail Cw) C₂ τ η x hq p p₁ l l₁ W K := by
  unfold SquareComparison
  intro R g u hg hu S hS O π ho ho' j X ψ hX hsec
  have hy₀ : 0 ≤ y := (abs_nonneg _).trans A.approx
  have hw0 : 0 < w := by linarith only [hw]
  have hR := zero_lt_one.trans_le H.radius
  have hL := H.big
  obtain ⟨hg1,hg2,hg3,hg4,hg5⟩ := gap_bounds H.radius (by linarith : 4 ≤ w) hsmall hs
  have hn := both_nonempty M.cells D.divides hg1 hg2 hS ho ho'
  have hgap0 : (0:ℝ) ≤ (gap (polaronR .d2 U) w:ℝ) := by positivity
  have hπ : SurfaceLaw .d2 R w 10 q O π := (cornerCubeUnion_quartic_surfaceLaw
    M.cells D.divides (by omega) (by push_cast at hg5; linarith only [hg5,hgap0]) hS).1
  have hM : 0 ≤ shellLimit .d2 w := by
    have := shellCoeff_pos .d2
    unfold shellLimit
    positivity
  have hjoin := hav K H.grid H.offset p M.cells (by omega) H.radius hsmall (Nat.le_ceil _)
    hg3 hg4 S hS hn A.trial A.large g hg rfl A.slope
    hM hy₀ (high_wall_nn .d2 D₀) A.sea hX hsec A.witness.recorded hu A.witness.bound
  have hrefer := price_reference A rfl H M M' hcb hb hv hv' hη hg hu
  have hfr : 1/w ≤ fringe/w := by
    apply div_le_div_of_nonneg_right _ hw0.le
    unfold fringe
    linarith only [shellCoeff_pos .d2]
  have hpay := pay (numbered A.witness.rec₀) hg hu
    (projected_unit (d := .d2) (g := g) (L := L) hg.sq_one ψ)
    (A.witness.load hg) hq D.divides (by omega) hw hr hr' hs (by norm_num : (0:ℝ) < 1/100)
    (by norm_num) hz ha hc hrate hC (load_ceiling_pos .d2).le hE hF hG h₂ hπ ⟨S,hS,rfl⟩ hn hstrip hlab hprice
    hfr (by positivity) hv hv hrefer
  have ha0 : 0 ≤ π.mean (vol .d2 R) :=
    Finset.sum_nonneg fun I _ => mul_nonneg (π.nonnegative _) (by unfold vol; positivity)
  have hvol : π.mean (vol .d2 R) ≤ volume .d2 U L :=
    (π.mean_le fun I _ => GlueAverage.vol_mono hR I).trans_eq
      ((π.mean_const _).trans (GlueAverage.vol_univ .d2 L R))
  have hadj := adjust_comparison ha0 hvol (wall_fee .d2 D₀ hw0 hR hwall) (area_nonneg q hR O)
    hy₀ hy A.approx hjoin
  refine hadj.trans (add_le_add le_rfl ?_)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hpay (zero_le_one.trans sample_one)).trans
    (interface_le hfee hR hw0 hb.le W K _))
  rw [mul_add (samples .d2)]
  exact add_le_add le_rfl (le_mul_of_one_le_left
    (mul_nonneg (by positivity) (area_nonneg q hR O)) sample_one)

end PlanarCost

end ExactHubbard.Coherent
