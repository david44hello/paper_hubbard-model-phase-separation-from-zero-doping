-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.MeasuredLoss
public import FromZero.SpinRealization
public import FromZero.MeasuredMarks
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.Flex
open MeasureTheory HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped Matrix ComplexConjugate

variable {d : Dim} {L l : ℕ} [NeZero L] {ι : Type} [Fintype ι]

open HubbardCoexistence.Phys.Plaquette Absorb
open Outside (unifSiteLaw)
open WeakExchange.Geometry FromZero.Patch FromZero.Leaf
variable {α : Type} [Fintype α] {q p : ℕ} {R w μ δ τ η : ℝ} {Z : Region d L} {f : ι → CWave d L}
open Outside (lossRegion lossCoeff thicken_subset_five)
open CellSurface

lemma five_away (G : Layout d L) {s : G.Record} {a : Sites d L}
    (ha : a ∈ corners d L G.q) (hc : inReach G s a) (t : Draw d G.q) :
    Absorb.fiveCube d L G.q a ⊆ (voidSide G s t)ᶜ := by
  intro x hx
  obtain ⟨z,hz,hx⟩ := Finset.mem_biUnion.mp hx
  have hzc := neighborhood_subset_corners G.grid.divides ha hz
  have hd := (mem_neighborhood_iff G.grid.positive G.grid.divides ha hzc).mp hz
  refine Finset.mem_compl.mpr fun h => ?_
  obtain ⟨_,y,hy,hn,hdy⟩ := hc
  apply hn
  refine void_side_near h hy ?_
  rw [foot,← Whitney.eq_cornerOf_of_mem_cube G.grid.divides hzc hx]
  exact (Whitney.torusMaxDist_triangle _ a _).trans (by omega)

theorem local_loss :
    ∃ C C₀ R₀ : ℝ, 0 < C ∧ 0 < C₀ ∧ 1 ≤ R₀ ∧
      ∀ {L p l N : ℕ} [NeZero L] [NeZero N] (G : Layout .d3 L)
        {s : G.Record} (t : Draw .d3 G.q) (hp : CellParams L p l)
        {τ R w C₂ : ℝ} {ι : Type} [Fintype ι] (F : Heat.Family ι .d3 L),
        2 ≤ N → 1 ≤ l → 20*(2*l+2) ≤ L → 0 < τ → R₀ ≤ R → 1 ≤ (G.q:ℝ)/R →
        21*w*R + (loopLen 3 (2*l):ℝ) ≤ G.q → nsq F = 1 →
        ∀ {a : Sites .d3 L}, a ∈ corners .d3 L G.q → inReach G s a →
        Heat.fiveEnergy .d3 R G.q F a ≤ C₂ * ((G.q:ℝ)/R)^3 →
        meshLoss hp τ (voidSide G s t)ᶜ F (lossRegion .d3 L G.q R w a) ≤
          lossCoeff .d3 C C₀ C₂ R τ l N * ((G.q:ℝ)/R)^3 := by
  obtain ⟨C,hC,hloss⟩ := mixed_loss .d3
  obtain ⟨C₀,R₀,hC₀,hR₀,hvol⟩ := five_occupancy .d3
  refine ⟨C,C₀,R₀,hC,hC₀,hR₀,?_⟩
  intro L p l N _ _ G s t hp τ R w C₂ ι _ F hN hl hL hτ hR hs hscale hn a ha hc hk
  have hr : 0 < R := zero_lt_one.trans_le (hR₀.trans hR)
  let u : ℝ := loopLen 3 (2*l)
  let Y := lossRegion .d3 L G.q R w a
  let B := Absorb.fiveCube .d3 L G.q a
  have h₁ : thicken .d3 u Y ⊆ B :=
    (Crude.thicken_thicken_subset _).trans
      (thicken_subset_five G.grid ha (by rw [add_comm]; exact hscale))
  have h₂ : Y ⊆ B := (Crude.self_subset_thicken (Nat.cast_nonneg _) _).trans h₁
  have h₃ := h₂.trans (five_away G ha hc t)
  have hv := hvol G.grid (by omega) hR hs ha F
  rw [hn,mul_one] at hv
  unfold meshLoss
  refine le_trans ((meshLaw .d3 L p l).mean_le ?_) (Law.mean_const _ _).le
  intro ω _
  let _ : Mesh := jitterMesh (validCellParams_iff_cellParams.mpr hp) ω
  have hg := hloss hN hl hL hτ hr (le_refl u) (voidSide G s t)ᶜ Y h₃ F
  have he := (mul_le_mul_of_nonneg_left (Crude.kinetic_mono h₁ F) (sq_nonneg R)).trans hk
  have ho := (Crude.occupation_mono h₂ F).trans (hv.trans
    (mul_le_mul_of_nonneg_left (add_le_add hk le_rfl) (by positivity)))
  refine hg.trans ((add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
    (mul_le_mul_of_nonneg_left ho (by positivity))).trans_eq ?_)
  unfold lossCoeff
  norm_num only [Dim.toNat]
  ring

end ExactHubbard.Coherent
