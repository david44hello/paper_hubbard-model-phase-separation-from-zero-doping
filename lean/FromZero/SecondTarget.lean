-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.SecondBound
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Contours
variable {d : Dim} {L : ℕ} [NeZero L] {U b c : ℝ} {G : Layout d L}
    {t : G.Record} {X : Occupation d L} {i : ℕ} {x : V d L}

open ChainRate

theorem leaf_of_second {D : Setup} (h : SecondLaw d D) : LeafTarget d D := by
  obtain ⟨b₀,hb₀,α,hα,h₂⟩ := h
  obtain ⟨H,hH,h₁⟩ := first_law d D
  refine ⟨b₀,hb₀,α,1/80,hα,by norm_num,fun _ => 1,fun _ _ => zero_lt_one,?_⟩
  filter_upwards [h₁] with R hR
  intro b hb
  have hb' : b ∈ Set.Ioo (0:ℝ) (1/8) := ⟨hb.1,hb.2.trans_lt hb₀.2⟩
  obtain ⟨M,hm,h₂⟩ := h₂ b hb
  have hp : 0 < unitPrice d b α := mul_pos hα (Real.rpow_pos_of_pos hb.1 _)
  refine ⟨M,hm,min (1/20) (unitPrice d b α) / H,by positivity,?_⟩
  intro δ hd c hc
  have hδ := (le_div_iff₀' hH).mp hd.2
  filter_upwards [hR b hb' M hm δ hd.1 (hδ.trans (min_le_left _ _)) c hc,
    h₂ c hc] with S hfirst hsecond
  refine ⟨H/2,by positivity,?_⟩
  filter_upwards [hfirst,hsecond,eventually_gt_atTop (0:ℝ)] with U hfirst hsecond hu
  intro m hsup k η hη
  filter_upwards [hfirst η hη,hsecond m hsup k η hη] with L hfirst hsecond
  intro inst Z hz G hG hpr
  rw [errorAt_eq G R hb.1.le hc.1.le (unit_volume_pos G hu 0).le hG.1.2.1]
  exact mean_bound hu (hδ.trans (min_le_right _ _))
    (hfirst Z hz G ⟨hG.1,hG.2.1,rfl,hG.2.2.2⟩ hpr) (hsecond Z hz G hG hpr)

theorem main_of_second (h : ∀ d, SecondLaw d (setupFor d)) :
    theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_3 ∧ theorem_7_1 :=
  main_of_leaf fun d => leaf_of_second (h d)

end FromZero.Leaf
