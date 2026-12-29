-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.RegionLabel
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

open WeakExchange.Absorb Clean HubbardCoexistence.Phys
variable {ψ : Vec d L} {K γ τ α : ℝ} {M r : ℕ}

/-- A unit vector converts the grid estimates for a normalized
wave into estimates on the two-valued phase field alone. -/
def marker (d : Dim) (L : ℕ) : Wave d L :=
  fun η => if η = (fun _ => none) then 1 else 0

lemma marker_unit (d : Dim) (L : ℕ) [NeZero L] : nsq (marker d L) = 1 := by
  simp [nsq,marker,apply_ite]

def jumps (G : Layout d L) (t : G.Record) (x : V d L) :=
  (G.centers 0).filter fun y =>
    (phase G t x).rich ∧ (phase G t y).sparse ∧ torusMaxDist x y ≤ G.q

lemma marker_value (G : Layout d L) (t : G.Record) (J : ℝ) :
    G.grid.payment J (phase G t) (marker d L) =
      ∑ a ∈ G.centers 0, ((jumps G t a).card : ℝ) := by
  have hn (x) : ¬ (phase G t x).mixed := by
    unfold phase Kind.mixed; split <;> simp
  have hh (x) : phase G t x ≠ .occupied := by
    unfold phase; split <;> simp
  simp only [Grid.payment,marker,apply_ite,norm_one,norm_zero,ite_pow,one_pow,
    zero_pow two_ne_zero,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [Grid.pay,hn,hh,ite_false,Finset.sum_const_zero,zero_add,Finset.filter_false,
    Finset.card_empty,Nat.cast_zero,zero_div,add_zero,jumps,base_corners,Finset.sum_boole]

lemma jump_cost (t : G.Record) (hx : x ∈ G.centers 0) :
    ((jumps G t x).card:ℝ) ≤
      if x ∈ F G t ∩ thick G (N G t) 1 then (3:ℝ)^d.toNat else 0 := by
  split
  · have hsub : jumps G t x ⊆ neighborhood d G.q 1 x := by
      intro y hy
      obtain ⟨hy,_,_,hd⟩ := Finset.mem_filter.mp hy
      rw [base_corners] at hx hy
      apply (mem_neighborhood_iff G.grid.positive G.grid.divides hx hy).mpr
      rwa [Whitney.torusMaxDist_comm,one_mul]
    exact_mod_cast (Finset.card_le_card hsub).trans (neighborhood_card (q := G.q) (r := 1) x)
  rename_i hn
  have h : jumps G t x = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun y hy => hn ?_
    obtain ⟨hy,hf,hs,hd⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_inter.mpr ⟨(rich_iff G t x).mp hf,
      Finset.mem_filter.mpr ⟨hx,y,(sparse_iff t hy).mp hs,by rwa [one_mul]⟩⟩
  simp [h]

def gridFactor (d : Dim) := (3:ℝ)^d.toNat * 3^d.toNat

theorem marker_payment (G : Layout d L) (t : G.Record) (hu : 0 < U) (J : ℝ)
    (hn : ‖ψ‖ = 1) :
    G.grid.payment J (phase G t) (marker d L) ≤
      gridFactor d * avg (d := d) ψ (P G U t) := by
  rw [marker_value,← Clean.avg_times]
  refine (avg_constant hn _).symm.le.trans (avg_mono_on fun X _ => ?_)
  refine (Finset.sum_le_sum fun a ha => jump_cost t ha).trans ?_
  have hsub : F G t ∩ thick G (N G t) 1 ⊆ G.centers 0 :=
    Finset.inter_subset_left.trans Finset.sdiff_subset
  rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr hsub,Finset.sum_const,nsmul_eq_mul,
    mul_comm,gridFactor,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa using boundary_volume G hu t X 1) (by positivity)

end FromZero.Leaf
