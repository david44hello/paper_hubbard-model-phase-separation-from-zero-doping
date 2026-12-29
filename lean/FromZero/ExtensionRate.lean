-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.AddedConditional
public import FromZero.LocalMove
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {d : Dim} {L : ℕ} [NeZero L] {r : ℕ} {s : Seeds (V d L)}
    {X B : Config (V d L)} {β : Pairs (V d L)} {C : ℝ}

def extensionRate (d : Dim) (r : ℕ) :=
  (((1+(r:ℝ))^(3*d.toNat+3))⁻¹ * (1/2:ℝ))^r

lemma extensionRate_pos (d : Dim) (r : ℕ) : 0 < extensionRate d r := by
  unfold extensionRate
  positivity

theorem extension_weight (hs : s.bounded) (hb : addition (distance (d := d)) r X B)
    (hv : Valid B β) (t : Bool) :
    extensionRate d r ≤ weight (law (d := d) s) B t β := by
  obtain ⟨_,_,he,hr,hd⟩ := hb
  have hc : β.card ≤ r := by
    have h : β.card = (doubles B).card := by
      rw [← hv.1,Finset.card_image_of_injOn hv.2.2.1]
    omega
  have hempty : marks B β = ∅ := by
    apply Finset.card_eq_zero.mp
    have hm := marks_card hv
    omega
  let m := ((1+(r:ℝ))^(3*d.toNat+3))⁻¹
  have hp : 0 < m := by unfold m; positivity
  have hm : m ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))
  have hlow : extensionRate d r ≤ ∏ _p ∈ β, m * (1/2:ℝ) := by
    rw [Finset.prod_const]
    exact pow_le_pow_of_le_one (by positivity) (by linarith) hc
  rw [weight,hempty,Finset.prod_empty,mul_one]
  refine hlow.trans (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp' => ?_)
  have hx : p.1 ∈ holes B := hv.2.1 (Finset.mem_image_of_mem _ hp')
  have hy : p.2 ∈ doubles B := by rw [← hv.1]; exact Finset.mem_image_of_mem _ hp'
  have hdist := hd (false,p.1) (Finset.mem_filter.mp hx).2 (true,p.2) (Finset.mem_filter.mp hy).2
  have hnn := distance_nonneg (d := d) p.1 p.2
  have hk : m ≤ (law (d := d) s).w p.1 p.2 :=
    (one_div _).symm.le.trans ((one_div_le_one_div_of_le
      (by positivity : 0 < (1+distance (d := d) p.1 p.2)^(3*d.toNat+3))
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hdist) _)).trans_eq (one_div _))
  refine mul_le_mul hk ?_ (by norm_num) (hp.le.trans hk)
  split
  · change (1:ℝ)/2 ≤ 1 - s.pair p.1 p.2
    linarith only [(hs.2 p.1 p.2).2]
  · norm_num

theorem probability_floor (hs : s.bounded) (ha : allowed X)
    (hb : addition (distance (d := d)) r X B) (hv : Valid B β)
    (t : Bool) (hC : 0 < C) (hpart : partition (law (d := d) s) (X ∪ B) t ≤
      C * partition (law (d := d) s) X t) :
    extensionRate d r / C ≤ mean (law (d := d) s) (X ∪ B) t (fun τ => ind (β ⊆ τ)) := by
  have hallowed : allowed (X ∪ B) := by
    have he : holes (X ∪ B) = holes X ∪ holes B := by ext x; simp [holes]
    have hf : doubles (X ∪ B) = doubles X ∪ doubles B := by ext x; simp [doubles]
    have hh : Disjoint (holes X) (holes B) :=
      Finset.disjoint_left.mpr fun _ hx hy =>
        Finset.disjoint_left.mp hb.1 (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    rw [allowed,he,hf,Finset.card_union_of_disjoint hh]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ha hb.2.2.1.symm.le)
  rw [extension_probability _ hb.1 hb.2.2.1 hv t,
    le_div_iff₀ (positive_law (d := d) hs hallowed t)]
  refine (mul_le_mul_of_nonneg_left hpart
    (div_pos (extensionRate_pos d r) hC).le).trans ?_
  rw [← mul_assoc,div_mul_cancel₀ _ hC.ne']
  exact mul_le_mul_of_nonneg_right (extension_weight hs hb hv t)
    (positive_law (d := d) hs ha t).le

end FromZero.Match
