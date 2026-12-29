-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.AdjacentMarks
public import FromZero.NearCorners
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Leaf Match HubbardCoexistence.Phys Absorb
variable {d : Dim} {L : ℕ} [NeZero L] {G : Layout d L} {t : G.Record}
  {ψ : Vec d L} {U : ℝ}

lemma contact_sum {a : V d L} (ha : a ∈ G.centers 0) (B : V d L → ℝ) (hb : 0 ≤ B a) :
    (∑ z ∈ G.centers 0, if torusMaxDist a z ≤ G.q then B a else 0) ≤
      (3:ℝ)^d.toNat * B a := by
  let S := (G.centers 0).filter fun z => torusMaxDist a z ≤ G.q
  have hh : S ⊆ neighborhood d G.q 1 a := by
    intro z hz
    obtain ⟨hz,hd⟩ := Finset.mem_filter.mp hz
    rw [base_corners] at ha hz
    exact (mem_neighborhood_iff G.grid.positive G.grid.divides ha hz).mpr
      (by rw [one_mul,Whitney.torusMaxDist_comm]; exact hd)
  have hc : (S.card:ℝ) ≤ 3^d.toNat := by
    exact_mod_cast (Finset.card_le_card hh).trans (neighborhood_card a)
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hb


lemma sum_contact {A B : SetOfSites d L} (hA : A ⊆ G.centers 0) (hB : B ⊆ G.centers 0)
    (f : V d L → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (∑ a ∈ A, ∑ z ∈ B, if torusMaxDist a z ≤ G.q then f a else 0) ≤
      (3:ℝ)^d.toNat * ∑ a ∈ G.centers 0, f a := by
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hA
    (fun a _ _ => mul_nonneg (by positivity) (hf a)))
  refine Finset.sum_le_sum fun a ha => ?_
  exact (Finset.sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ =>
    ite_nonneg (hf a) le_rfl)).trans (contact_sum (hA ha) f (hf a))

theorem near_cover (hn : ‖ψ‖ = 1) (v : V d L → ℝ)
    (hv : ∀ a ∈ nearCubes G t, 0 ≤ v a)
    (hm : ∀ a ∈ mixed G t, 1 + avg (d := d) ψ (fun X => Labels.u G U X 0 a) ≤ v a)
    (ho : ∀ a ∈ occupied G t, 1 / G.scale U 0 ^ d.toNat ≤ v a)
    (hp : ∀ a ∈ Labels.F G t, ∀ z ∈ few G t, torusMaxDist a z ≤ G.q → 1 ≤ v a + v z) :
    avg (d := d) ψ (P G U t) ≤ (2 + 2*(3:ℝ)^d.toNat) * ∑ a ∈ nearCubes G t, v a := by
  let Q := G.centers 0
  let B := nearCubes G t
  let f := fun a => if a ∈ B then v a else 0
  have hf (a) : 0 ≤ f a := by unfold f; split; exact hv a (by assumption); exact le_rfl
  have hB : B ⊆ Q := Finset.filter_subset _ _
  have hsum : ∑ a ∈ Q, f a = ∑ a ∈ B, v a := by
    unfold f
    rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr hB]
  have hmem (a) (hc : a ∈ Q) (ha : a ∈ contour G t) : a ∈ B :=
    Finset.mem_filter.mpr ⟨hc,a,ha,by rw [Whitney.torusMaxDist_self]; omega⟩
  let A := Q ∩ Labels.F G t
  let Z := Q ∩ few G t
  let g (a z) := if torusMaxDist a z ≤ G.q then f a else 0
  have h₁ (a) (ha : a ∈ A) (z) (hz : z ∈ Z) :
      ind (torusMaxDist a z ≤ G.q) ≤ g a z + g z a := by
    obtain ⟨hac,haf⟩ := Finset.mem_inter.mp ha
    obtain ⟨hzc,hzf⟩ := Finset.mem_inter.mp hz
    unfold g ind
    rw [Whitney.torusMaxDist_comm z a]
    split
    · rename_i hd
      have hac' : a ∈ contour G t :=
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haf,z,hzf,hd⟩)
      have hz' : z ∈ B := Finset.mem_filter.mpr ⟨hzc,a,hac',by
        rw [Whitney.torusMaxDist_comm,add_mul,one_mul]; omega⟩
      simpa only [f,ite_eq_left (hmem a hac hac'),ite_eq_left hz'] using hp a haf z hzf hd
    norm_num
  have h₂ : (∑ a ∈ A, ∑ z ∈ Z, ind (torusMaxDist a z ≤ G.q)) ≤
      2*(3:ℝ)^d.toNat * ∑ a ∈ B, v a := by
    refine (Finset.sum_le_sum fun a ha => Finset.sum_le_sum (h₁ a ha)).trans ?_
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a z => g z a),← hsum,mul_assoc,_root_.two_mul]
    exact add_le_add (sum_contact Finset.inter_subset_left Finset.inter_subset_left f hf)
      (sum_contact Finset.inter_subset_left Finset.inter_subset_left f hf)
  have hmix : Q ∩ mixed G t ⊆ B := fun a ha =>
    hmem a (Finset.mem_inter.mp ha).1 (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_inter.mp ha).2))
  have hocc : Q ∩ occupied G t ⊆ B := fun a ha =>
    hmem a (Finset.mem_inter.mp ha).1 (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_inter.mp ha).2))
  have h₃ : avg (d := d) ψ (fun X => ∑ a ∈ Q ∩ mixed G t, (1 + Labels.u G U X 0 a)) ≤
      ∑ a ∈ B, v a := by
    change (original (d := d) ψ hn).mean (fun X => ∑ a ∈ Q ∩ mixed G t, (1 + Labels.u G U X 0 a)) ≤ _
    rw [Law.mean_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hmix (fun a ha _ => hv a ha))
    refine Finset.sum_le_sum fun a ha => ?_
    rw [Law.mean_add,Law.mean_const]
    exact hm a (Finset.mem_inter.mp ha).2
  have h₄ : ((Q ∩ occupied G t).card:ℝ) / G.scale U 0 ^ d.toNat ≤ ∑ a ∈ B, v a := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hocc (fun a ha _ => hv a ha))
    simpa only [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] using
      Finset.sum_le_sum (s := Q ∩ occupied G t) (fun a ha => ho a (Finset.mem_inter.mp ha).2)
  unfold P pay
  rw [Clean.avg_plus,Clean.avg_plus,avg_constant hn,avg_constant hn]
  change _ + (∑ a ∈ A, ∑ z ∈ Z, ind (torusMaxDist a z ≤ G.q)) +
    ((Q ∩ occupied G t).card:ℝ) / G.scale U 0 ^ d.toNat ≤ _
  refine (add_le_add (add_le_add h₃ h₂) h₄).trans_eq ?_
  unfold B
  ring

end FromZero.Patch
