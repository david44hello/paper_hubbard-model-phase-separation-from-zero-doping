-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Empty
public import WeakExchange.AbsorbDist
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Match Whitney
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {U b c₅ : ℝ} {s : G.Record} {X : Occupation d L}

def nearPay (s : G.Record) := thick G (border G s ∪ occupied G s) 1

lemma nearPay_card (hu : 0 < U) (s : G.Record) (X : Occupation d L) :
    ((nearPay G s).card:ℝ) ≤ 3^d.toNat * (1 + G.scale U 0 ^ d.toNat) * P G U s X := by
  let A := border G s ∪ occupied G s
  have hsub : A ⊆ G.centers 0 := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact border_sub G s h
    · exact ((in_cells G (s := s) (· = .low) x).mp h).1
  have he : nearPay G s ⊆ A.biUnion (neighborhood d G.q 1) := by
    intro x hx
    obtain ⟨hc,y,hy,hxy⟩ := Finset.mem_filter.mp hx
    have hy' := hsub hy
    rw [base_corners] at hc hy'
    obtain ⟨k,hk,eq⟩ := near_offset (r := 1) G.grid.positive G.grid.divides hc hy' hxy
    exact Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_image.mpr
      ⟨k,Fintype.mem_piFinset.mpr (fun j => Finset.mem_Icc.mpr (hk j)),eq.symm⟩⟩
  have hnat := (Finset.card_le_card he).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => neighborhood_card z))
  rw [Finset.sum_const,smul_eq_mul,mul_comm] at hnat
  have hcard : (A.card:ℝ) ≤ (border G s).card + ((occupied G s).card:ℝ) := by
    exact_mod_cast Finset.card_union_le (border G s) (occupied G s)
  have hoc := (div_le_iff₀ (pow_pos (unit_volume_pos G hu 0) d.toNat)).mp
    (price_components G hu s X).2
  have ha := hcard.trans (add_le_add (border_card G hu s X) hoc)
  refine (show ((nearPay G s).card:ℝ) ≤ 3^d.toNat * A.card by
    exact_mod_cast hnat).trans ?_
  refine (mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ 3^d.toNat)).trans_eq ?_
  ring

lemma void_support {z x : V d L} (hz : z ∈ voids G s) (hp : z ∉ nearPay G s)
    (hc : G.grid.χ z x ≠ 0) : x ∈ voidSites G s := by
  have hz' := ((in_cells G (s := s) (· = .negative) z).mp hz).1
  have hz'' := hz'
  rw [base_corners] at hz''
  obtain ⟨y,hy,hxy⟩ := G.grid.support z hz'' x hc
  let a := cornerOf G.q x
  have ha : a ∈ corners d L G.q := cornerOf_mem_corners x
  have hxa : x ∈ cube G.q a := mem_cube_cornerOf G.grid.positive x
  have had : torusMaxDist a z ≤ G.q := by
    simpa using Absorb.torusMaxDist_corners_le_of_mem_cube (m := 1) G.grid.positive
      G.grid.divides ha hz'' hxa hy (by omega)
  have hn : a ∉ border G s ∪ occupied G s := by
    intro h
    exact hp (Finset.mem_filter.mpr ⟨hz',a,h,by rwa [Whitney.torusMaxDist_comm,one_mul]⟩)
  rw [← base_corners] at ha
  rcases in_some_class G s ha with h|h|h|h
  · exact (hn (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨h,z,Finset.mem_union_right _ hz,had⟩)))).elim
  · exact (hn (Finset.mem_union_left _ (Finset.mem_union_left _ h))).elim
  · exact (hn (Finset.mem_union_right _ h)).elim
  · exact Finset.mem_biUnion.mpr ⟨a,h,hxa⟩

lemma remote_void (s : G.Record) (X : Occupation d L) :
    ∑ z ∈ voids G s \ nearPay G s, n G X 0 z ≤
      ∑ x ∈ voidSites G s, realProb d X x := by
  let A := voids G s \ nearPay G s
  have ha : A ⊆ corners d L G.q := by
    rw [← base_corners]
    exact fun z hz => ((in_cells G (s := s) (· = .negative) z).mp (Finset.mem_sdiff.mp hz).1).1
  rw [← localSum_total]
  have he : ∑ x ∈ voidSites G s, realProb d X x =
      ∑ x : V d L, if x ∈ voidSites G s then realProb d X x else 0 := by simp
  rw [he]
  refine Finset.sum_le_sum fun x _ => ?_
  change localSum G X x A ≤ _
  split
  · unfold localSum
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (realProb_nonneg _)
      ((Finset.sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => sq_nonneg _)).trans_eq
        (G.grid.partition x))
  · rename_i hn
    apply le_of_eq
    refine Finset.sum_eq_zero fun z hz => ?_
    obtain ⟨hz,hp⟩ := Finset.mem_sdiff.mp hz
    have hc : G.grid.χ z x = 0 := by_contra fun hc => hn (void_support G hz hp hc)
    simp [hc]

theorem void_smooth (hu : 0 < U) (hx : amp G U b c₅ s X ≠ 0)
    (ha : allowed (defects (d := d) X)) :
    ∑ z ∈ voids G s, n G X 0 z ≤
      2 * G.scale U 0 ^ (d.toNat+2) * Jcost G U b c₅ s X +
      3^d.toNat * (1 + G.scale U 0 ^ d.toNat) * P G U s X := by
  have hsub : voids G s ∩ nearPay G s ⊆ voids G s := Finset.inter_subset_left
  have he : voids G s \ (voids G s ∩ nearPay G s) = voids G s \ nearPay G s := by
    ext z
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  rw [← Finset.sum_sdiff hsub, he]
  refine add_le_add ((remote_void G s X).trans (void_total G hu hx ha)) ?_
  have hc : ∑ z ∈ voids G s ∩ nearPay G s, n G X 0 z ≤
      ∑ _z ∈ voids G s ∩ nearPay G s, (1:ℝ) :=
    Finset.sum_le_sum fun z hz => (void_count G hx (Finset.mem_inter.mp hz).1).trans (by norm_num)
  rw [Finset.sum_const,nsmul_eq_mul,mul_one] at hc
  exact hc.trans ((Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)).trans
    (nearPay_card G hu s X))

end FromZero
