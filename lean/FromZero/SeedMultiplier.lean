-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.LeafDebits
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Record
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open Labels Clean FixedU.BeforeCut HubbardCoexistence.Phys
variable {d : Dim} {L j r h : ℕ} [NeZero L] {U b c C₀ ε : ℝ} {G : Layout d L}
    {Q : SetOfSites d L} {q : Bool} {Z : Potential d L} {ψ : Vec d L}
    {x : V d L} {w : Mark → Occupation d L → ℝ}
    {X Y : Occupation d L} {M K : ℝ} {S : ℝ}
open Match
variable {A B F : ℝ}

/-- At level zero the normalized squared steepness is linear in
the base scale, with a coefficient independent of the layout. -/
lemma base_steep_sq_div (hb : 0 < b) (hc : 0 < c) (hs : 0 < G.scale U 0) :
    G.steep U b c 0 ^ 2 / G.scale U 0 ^ (2*d.toNat) =
      c/2 * Layout.gap b 0 * G.scale U 0 := by
  have hg : 0 < Layout.gap b 0 := by
    unfold Layout.gap
    positivity
  have hp : G.scale U 0 ^ (2*d.toNat-1) * G.scale U 0 =
      G.scale U 0 ^ (2*d.toNat) := by
    rw [← pow_succ,Nat.sub_add_cancel (by cases d <;> decide : 1 ≤ 2*d.toNat)]
  rw [Layout.steep,Real.sq_sqrt (by positivity),
    div_eq_iff (pow_pos hs (2*d.toNat)).ne',← hp]
  ring

/-- For a sufficiently large base scale every nonfull mark has
seed weight at least one, uniformly in the layout and in U. -/
theorem base_weight_large (d : Dim) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ S : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L], ∀ G : Layout d L, ∀ U : ℝ,
      S ≤ G.scale U 0 → ∀ m : Mark, m ≠ .full → 1 ≤ seedNodeWeight G U b c 0 m := by
  let a := c/2 * Layout.gap b 0
  have ha : 0 < a := by
    unfold a Layout.gap
    positivity
  filter_upwards [eventually_ge_atTop (1/a)] with S hS
  intro L inst G U hs m hm
  have h₀ : 0 < G.scale U 0 := (div_pos zero_lt_one ha).trans_le (hS.trans hs)
  have h₁ : 1 ≤ a * G.scale U 0 := (div_le_iff₀' ha).mp (hS.trans hs)
  have hi : Match.ind (m ≠ .full) = 1 := by simp [Match.ind,hm]
  rw [seedNodeWeight,base_steep_sq_div hb hc h₀,hi]
  exact one_le_mul_of_one_le_of_one_le h₁ (le_add_of_nonneg_right (sq_nonneg _))

/-- A nonnegative cost on the fine cells is covered by its weighted
sum over all read blocks whenever the nonfull base weights dominate one.
This comparison applies to every record. -/
lemma fine_sum_le_weighted_reads (hu : 0 < U) (b c : ℝ) (t : G.Record)
    (h : ∀ m : Mark, m ≠ .full → 1 ≤ seedNodeWeight G U b c 0 m)
    (f : ℕ → V d L → ℝ) (hf : ∀ i y, 0 ≤ f i y) :
    (∑ y ∈ N G t, f 0 y) ≤
      ∑ i : Fin (G.k+1), ∑ y ∈ G.centers i,
        if t i y = .none then 0 else seedNodeWeight G U b c i (t i y) * f i y := by
  let z : Fin (G.k+1) := ⟨0,Nat.zero_lt_succ G.k⟩
  let p (i : Fin (G.k+1)) (y : V d L) : ℝ :=
    if t i y = .none then 0 else seedNodeWeight G U b c i (t i y) * f i y
  have hp (i : Fin (G.k+1)) (y : V d L) : 0 ≤ p i y := by
    unfold p
    split
    · exact le_rfl
    · exact mul_nonneg (seedNodeWeight_nonnegative G hu b c i (t i y)) (hf i y)
  have hmark (m : Mark) : fine m → m ≠ .none ∧ m ≠ .full := by
    cases m <;> simp [fine]
  calc
    _ ≤ ∑ y ∈ G.centers 0, p z y := by
      rw [Labels.N,Labels.cells,Finset.sum_filter]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : fine (G.tag t 0 y)
      · rw [ite_eq_left hy]
        rw [Layout.tag,dite_eq_left (Nat.zero_le G.k)] at hy
        obtain ⟨hn,hm⟩ := hmark (t z y) hy
        unfold p
        rw [ite_eq_right hn]
        exact le_mul_of_one_le_left (hf 0 y) (h _ hm)
      · rw [ite_eq_right hy]
        exact hp z y
    _ ≤ _ := Finset.single_le_sum
      (f := fun i : Fin (G.k+1) => ∑ y ∈ G.centers i, p i y)
      (fun i _ => Finset.sum_nonneg fun y _ => hp i y) (Finset.mem_univ z)

/-- Proposition 5.3. Charge the fine path bills to the actual leaf
seed with the common square-root multiplier. -/
theorem fine_paths (hu : 0 < U) (b c ε : ℝ) (he : 0 ≤ ε) (t : G.Record)
    (X : Occupation d L)
    (h : ∀ m : Mark, m ≠ .full → 1 ≤ seedNodeWeight G U b c 0 m) :
    (∑ y ∈ N G t, pathBill G U ε 0 y X) ≤
      polaronR d U ^ 2 * Real.sqrt U *
      (Jcost G U b c t X + ε * exchangeJ U *
        count (bare (d := d)) (defects (d := d) X) (seed G U b c t)) := by
  have hε : 0 ≤ ε * exchangeJ U :=
    mul_nonneg he (div_nonneg (by norm_num) hu.le)
  let f (i : ℕ) (y : V d L) :=
    blockPaths G i y X + ε * exchangeJ U * blockCountAt G i y X
  have hf (i : ℕ) (y : V d L) : 0 ≤ f i y := by
    obtain ⟨hJ,hN⟩ := paths_nn G i y X
    exact add_nonneg hJ (mul_nonneg hε hN)
  unfold pathBill
  rw [← Finset.mul_sum,mul_assoc (polaronR d U ^ 2) (Real.sqrt U)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (fine_sum_le_weighted_reads (G := G) hu b c t h f hf).trans
    (read_pathCost_add_count_le G hu b c t X hε)

end FromZero.Record
