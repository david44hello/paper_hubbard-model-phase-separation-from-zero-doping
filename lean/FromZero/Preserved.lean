-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PatchMeans
public import FromZero.PortionBound
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {r : ℕ}
    {U C ε μ : ℝ} {F : Family d L} {x y : V d L} {A B : SetOfSites d L}
    {ψ : Vec d L} {f g : Ensemble d L}


lemma empty_local (x : V d L) : LocalOn {x} (emptyOp x) := by
  have hx : x ∈ ({x} : SetOfSites d L) := Finset.mem_singleton_self _
  exact .mul (.sub .one (.gen hx hx)) (.sub .one (.gen hx hx))

lemma double_local (x : V d L) : LocalOn {x} (doubleOp x) := by
  have hx : x ∈ ({x} : SetOfSites d L) := Finset.mem_singleton_self _
  exact .mul (.gen hx hx) (.gen hx hx)

lemma site_local (d : Dim) (U μ : ℝ) (x : V d L) : LocalOn {x} (onSite d U μ x) :=
  .add (.smul _ (double_local x)) (.smul _ (.sub (empty_local x) (double_local x)))

lemma hop_local (d : Dim) (x y : V d L) : LocalOn {x,y} (bondHopD (d := d) x y) :=
  Leaf.local_of_commute (outsideCommute_bondHopD x y) (commute_localElectrons_bondHopD x y)

lemma Same.count_eq (h : Same A f g) (hx : x ∈ A) : count f x = count g x := by
  have hs := Finset.singleton_subset_iff.mpr hx
  rw [count,count,h _ hs _ (empty_local x),h _ hs _ (double_local x)]

lemma adj_max (ha : (torusGraph d.toNat L).Adj x y) : torusMaxDist x y ≤ 1 := by
  exact_mod_cast (Match.torusMaxDist_le_distance (d := d) x y).trans (Match.distance_le_one_of_adj ha)

lemma edges_local (hr : 1 ≤ r) (hs : safe r x A) (U : ℝ) :
    LocalOn A (edges d U x) := by
  have hx := hs x (by simp)
  refine .smul _ (LocalOn.finset_sum _ _ fun y _ => ?_)
  unfold bondAt
  split
  · rename_i h
    have hy := hs y ((adj_max h).trans hr)
    have hsub : ({x,y} : SetOfSites d L) ⊆ A := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact hx
      exact (Finset.mem_singleton.mp hz).symm ▸ hy
    exact .sub (.mono hsub (hop_local d x y)) (.smul _ (.singletOp_mem hx hy))
  exact .zero

lemma site_same (hz : Z.good U C ε r) (hr : 3 ≤ r)
    (h : Same A f g) (hs : safe r x A) (μ : ℝ) :
    siteEnergy Z U μ f x = siteEnergy Z U μ g x := by
  have hx := hs x (by simp)
  have hshort : ∀ S : SetOfSites d L, r < S.card → Z.short S = 0 :=
    fun S hS => (hz.2.2.2.2.2.2.1 S).1 (hr.trans_lt hS)
  have htail := hz.2.2.2.2.2.2.2.1
  simp only [siteEnergy,starOp,avg_plus]
  rw [h _ (Finset.singleton_subset_iff.mpr hx) _ (site_local d U μ x),
    portion_same hz.1 hshort hs h,portion_same hz.2.2.2.1 htail hs h,
    h _ (Finset.Subset.refl _) _ (edges_local (by omega) hs U)]

lemma outside_strip {x : V d L} (hL : 2 ≤ L) (hx : x ∈ A) (h : x ∉ Leaf.strip A r) :
    safe r x A := by
  intro y hy
  by_contra hya
  obtain ⟨w,hw,hxw⟩ := CellSurface.exists_mem_rim_le_torusMaxDist hL hx hya
  exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,Finset.mem_union_left _ hw,
    Nat.cast_le.mpr (hxw.trans hy)⟩)

end FromZero.Patch
