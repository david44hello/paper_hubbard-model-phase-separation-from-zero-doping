-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PriceTree
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Record
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)
    {s t : G.Record} {j : ℕ} {x : V d L} {A : SetOfSites d L}

lemma batch_empty (s : G.Record) (j : ℕ) : batch G s j ∅ = {s} := by
  ext t
  rw [batch_mem,Finset.mem_singleton]
  simp only [assign,Finset.notMem_empty,and_false,ite_false]
  exact ⟨fun h => funext fun i => funext (h i),fun h => by subst t; simp⟩

lemma batch_insert (hx : x ∉ A) :
    batch G s j (insert x A) = (batch G s j {x}).biUnion (fun u => batch G u j A) := by
  ext t
  rw [batch_mem,Finset.mem_biUnion]
  constructor
  · intro ht
    let u : G.Record := fun i y => if i.val = j ∧ y = x then t i y else s i y
    refine ⟨u,(batch_mem G).mpr ?_,(batch_mem G).mpr ?_⟩
    · intro i y
      simp only [u,Finset.mem_singleton]
      have h := ht i y
      simp only [Finset.mem_insert] at h
      split_ifs at h ⊢ <;> first | assumption | rfl | grind
    · intro i y
      unfold u
      have h := ht i y
      simp only [Finset.mem_insert] at h
      split_ifs at h ⊢ <;> first | assumption | rfl | grind
  · rintro ⟨u,hu,ht⟩ i y
    have h₁ := (batch_mem G).mp hu i y
    have h₂ := (batch_mem G).mp ht i y
    simp only [Finset.mem_singleton] at h₁
    simp only [Finset.mem_insert]
    split_ifs at h₁ h₂ ⊢ <;> grind

lemma batch_sum (s : G.Record) (j : ℕ) (f : G.Record → ℝ) (hx : x ∉ A) :
    ∑ t ∈ batch G s j (insert x A), f t =
    ∑ u ∈ batch G s j {x}, ∑ t ∈ batch G u j A, f t := by
  rw [batch_insert G hx]
  apply Finset.sum_biUnion
  intro u hu v hv hne
  refine Finset.disjoint_left.mpr fun t ht ht' => ?_
  have ht₁ := assign_agrees ((batch_mem G).mp ht) (show agrees G t t from fun _ _ _ => rfl)
  have ht₂ := assign_agrees ((batch_mem G).mp ht') (show agrees G t t from fun _ _ _ => rfl)
  exact hne ((assign_unique ((batch_mem G).mp hu) ht₁).trans
    (assign_unique ((batch_mem G).mp hv) ht₂).symm)

lemma batch_le (f : G.Record → ℝ)
    (h : ∀ s : G.Record, ∀ j ≤ G.k, ∀ x ∈ G.centers j, G.tag s j x = .none →
      ∑ t ∈ batch G s j {x}, f t ≤ f s)
    (hv : pending G s j A) : ∑ t ∈ batch G s j A, f t ≤ f s := by
  induction A using Finset.induction_on generalizing s with
  | empty => rw [batch_empty G,Finset.sum_singleton]
  | @insert x A hx ih =>
    obtain ⟨hj,hA,hv⟩ := hv
    have hxx := Finset.mem_insert_self x A
    rw [batch_sum G s j f hx]
    refine (Finset.sum_le_sum fun u hu => ?_).trans (h s j hj x (hA hxx) (hv x hxx))
    refine ih ⟨hj,(Finset.subset_insert x A).trans hA,?_⟩
    intro y hy
    have hne : y ≠ x := fun he => hx (he ▸ hy)
    have htag := (batch_mem G).mp hu ⟨j,by omega⟩ y
    simp only [Finset.mem_singleton,hne,and_false,ite_false] at htag
    rw [Layout.tag,dite_eq_left hj,htag]
    simpa only [Layout.tag,dite_eq_left hj] using hv y (Finset.mem_insert_of_mem hy)

theorem read_sum (f : G.Record → ℝ)
    (h : ∀ s : G.Record, ∀ j ≤ G.k, ∀ x ∈ G.centers j, G.tag s j x = .none →
      ∑ t ∈ batch G s j {x}, f t ≤ f s) :
    ∑ t ∈ leaves G, f t ≤ f (fun _ _ => .none) :=
  price_tree G f fun _ _ _ hv => batch_le G f h hv

def labels (j : ℕ) : Finset Mark := Finset.univ.filter (permitted j)

def writeMark (s : G.Record) (j : ℕ) (x : V d L) (m : Mark) :=
  fill G (fun _ _ => m) s j {x}

lemma written (s : G.Record) (hj : j ≤ G.k) (x : V d L) (m : Mark) :
    G.tag (writeMark G s j x m) j x = m := by
  simp [Layout.tag,hj,writeMark,fill]

lemma write_in_batch (hj : j ≤ G.k) (hx : G.tag s j x = .none)
    {m : Mark} (hm : m ∈ labels j) :
    writeMark G s j x m ∈ batch G s j {x} := by
  rw [batch_mem G]
  intro i y
  simp only [writeMark,fill,Finset.mem_singleton]
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    rw [Layout.tag,dite_eq_left hj] at hx
    exact ⟨hx,(Finset.mem_filter.mp hm).2⟩
  · rfl

lemma single_batch (hj : j ≤ G.k) (hx : G.tag s j x = .none) (f : G.Record → ℝ) :
    ∑ t ∈ batch G s j {x}, f t = ∑ m ∈ labels j, f (writeMark G s j x m) := by
  symm
  refine Finset.sum_bij (fun m _ => writeMark G s j x m)
    (fun _ hm => write_in_batch G hj hx hm) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ he
    have h := congrArg (fun t => G.tag t j x) he
    simpa only [written G _ hj] using h
  intro t ht
  have ha := (batch_mem G).mp ht
  let m := G.tag t j x
  have hm : m ∈ labels j := by
    have h := ha ⟨j,by omega⟩ x
    simp only [Finset.mem_singleton,and_self,ite_true] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [m,Layout.tag,hj] using h.2⟩
  refine ⟨m,hm,?_⟩
  funext i y
  have h := ha i y
  simp only [writeMark,fill,Finset.mem_singleton] at *
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := he
    simp [m,Layout.tag,hj]
  · rename_i he
    rw [ite_eq_right he] at h
    exact h.symm

end FromZero.Record
