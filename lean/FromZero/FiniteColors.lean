-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.Circuit
public import FixedU.Reach
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open FixedU.BeforeCut HubbardCoexistence.Phys
namespace Circuit
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Coordinate reduction to the side-four torus. The divisibility
hypothesis makes this a well-defined projection of the actual torus. -/
def siteModFour (hL : 4 ∣ L) (x : V d L) : V d 4 :=
  fun j => ZMod.castHom hL (ZMod 4) (x j)

/-- The set of residues occupied by a support. -/
def fourPattern (hL : 4 ∣ L) (S : SetOfSites d L) : SetOfSites d 4 :=
  S.image (siteModFour (d := d) hL)

omit [NeZero L] in
lemma mem_shiftS_iff {t x : V d L} {S : SetOfSites d L} :
    x ∈ Spin.shiftS (d := d) t S ↔ ∃ y ∈ S, t + y = x := by
  change x ∈ S.map (Equiv.addLeft t).toEmbedding ↔ _
  exact Finset.mem_map

omit [NeZero L] in
lemma siteModFour_add (hL : 4 ∣ L) {t : V d L}
    (ht : fourShift (d := d) t) (x : V d L) :
    siteModFour (d := d) hL (t+x) = siteModFour (d := d) hL x := by
  obtain ⟨u,rfl⟩ := ht
  funext j
  change ZMod.castHom hL (ZMod 4) ((4 : ℕ) • u j + x j) =
    ZMod.castHom hL (ZMod 4) (x j)
  rw [map_add,nsmul_eq_mul,map_mul,map_natCast,ZMod.natCast_self,zero_mul,zero_add]

omit [NeZero L] in
lemma fourPattern_shift (hL : 4 ∣ L) (t : V d L)
    (ht : fourShift (d := d) t) (S : SetOfSites d L) :
    fourPattern (d := d) hL (Spin.shiftS (d := d) t S) =
      fourPattern (d := d) hL S := by
  unfold fourPattern
  ext z
  constructor
  · intro hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨x,hx,rfl⟩ := (mem_shiftS_iff (d := d)).mp hy
    exact Finset.mem_image.mpr ⟨x,hx,(siteModFour_add hL ht x).symm⟩
  · intro hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨t+x,
      (mem_shiftS_iff (d := d)).mpr ⟨x,hx,rfl⟩,siteModFour_add hL ht x⟩

/-- Equal residues force every coordinate of the torus difference
to have a representative divisible by four. -/
lemma dvd_sub_of_siteModFour_eq (hL : 4 ∣ L) {x y : V d L}
    (he : siteModFour (d := d) hL x = siteModFour (d := d) hL y)
    (j : Fin d.toNat) : 4 ∣ (x j - y j).val := by
  let f : ZMod L →+* ZMod 4 := ZMod.castHom hL (ZMod 4)
  have hj : f (x j) = f (y j) := congrFun he j
  apply (ZMod.natCast_eq_zero_iff (x j - y j).val 4).mp
  rw [← map_natCast f,ZMod.natCast_zmod_val,map_sub,hj,sub_self]

lemma fourShift_sub_of_siteModFour_eq (hL : 4 ∣ L) {x y : V d L}
    (he : siteModFour (d := d) hL x = siteModFour (d := d) hL y) :
    fourShift (d := d) (x-y) := by
  have hv (j : Fin d.toNat) : ∃ k : ℕ, (x j - y j).val = 4*k :=
    dvd_sub_of_siteModFour_eq hL he j
  choose k hk using hv
  refine ⟨fun j => (k j : ZMod L),?_⟩
  funext j
  change x j - y j = (4 : ℕ) • (k j : ZMod L)
  rw [nsmul_eq_mul,← Nat.cast_mul,← hk j,ZMod.natCast_zmod_val]

/-- Two different lifts of a residue are separated by at least four
in the periodic maximum distance. -/
lemma eq_of_siteModFour_eq (hL : 4 ∣ L) {x y : V d L}
    (he : siteModFour (d := d) hL x = siteModFour (d := d) hL y)
    (hd : torusMaxDist x y < 4) : x = y := by
  funext j
  have hv := dvd_sub_of_siteModFour_eq hL he j
  have hw : 4 ∣ L - (x j - y j).val := Nat.dvd_sub hL hv
  have hj := (Whitney.coordDist_le_torusMaxDist (d := d) x y j).trans_lt hd
  obtain ⟨m,hm⟩ := hv
  obtain ⟨n,hn⟩ := hw
  apply Whitney.coordDist_eq_zero.mp
  unfold Whitney.coordDist at hj ⊢
  omega

/-- The strict path-length bound gives diameter at most two for
a connected support of at most three sites. -/
lemma short_support_dist {S : SetOfSites d L}
    (hS : Perturbation.Supported (d := d) 3 S)
    {x y : V d L} (hx : x ∈ S) (hy : y ∈ S) :
    torusMaxDist x y < 3 := by
  obtain ⟨p,hp⟩ := hS.2.exists_isPath ⟨x,hx⟩ ⟨y,hy⟩
  have hl : p.length < S.card := by simpa using hp.length_lt
  let i : SimpleGraph.Hom ((torusGraph d.toNat L).induce (S : Set (V d L)))
      (torusGraph d.toNat L) :=
    { toFun := Subtype.val, map_rel' := fun h => h }
  refine (FixedU.Budget.near_walk (d := d) (p.map i)).trans_lt ?_
  rw [SimpleGraph.Walk.length_map]
  exact hl.trans_le hS.1

lemma fourPattern_card (hL : 4 ∣ L) {S : SetOfSites d L}
    (hS : Perturbation.Supported (d := d) 3 S) :
    (fourPattern (d := d) hL S).card = S.card := by
  unfold fourPattern
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  exact eq_of_siteModFour_eq hL he ((short_support_dist hS hx hy).trans (by norm_num))

/-- A match at one site determines the translation on the entire
connected support. At each edge the proposed lift is within one step
of the previous match, and the target support has diameter at most
two. Thus the two lifts of the next residue are less than four apart. -/
lemma shift_eq_of_anchor (hL : 4 ∣ L) {S T : SetOfSites d L}
    (hS : Perturbation.Supported (d := d) 3 S)
    (hT : Perturbation.Supported (d := d) 3 T)
    (hP : fourPattern (d := d) hL S = fourPattern (d := d) hL T)
    {t : V d L} (ht : fourShift (d := d) t)
    {a : V d L} (ha : a ∈ S) (hta : t+a ∈ T) :
    Spin.shiftS (d := d) t S = T := by
  have step {x y : V d L} (hxy : (torusGraph d.toNat L).Adj x y)
      (hy : y ∈ S) (hx : t+x ∈ T) : t+y ∈ T := by
    have hm : siteModFour (d := d) hL y ∈ fourPattern (d := d) hL T := by
      rw [← hP]
      exact Finset.mem_image_of_mem _ hy
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hm
    have hedge : torusMaxDist (t+y) (t+x) = 1 := by
      rw [add_comm t y,add_comm t x,Whitney.torusMaxDist_add_right (d := d)]
      exact Whitney.torusMaxDist_of_adj (d := d) hxy.symm
    have hd : torusMaxDist (t+y) z < 4 := by
      refine (Whitney.torusMaxDist_triangle (d := d) (t+y) (t+x) z).trans_lt ?_
      rw [hedge]
      have hh := short_support_dist hT hx hz
      omega
    have heq : t+y = z :=
      eq_of_siteModFour_eq hL ((siteModFour_add hL ht y).trans he.symm) hd
    rw [heq]
    exact hz
  have along {x y : ↥(S : Set (V d L))}
      (p : ((torusGraph d.toNat L).induce (S : Set (V d L))).Walk x y) :
      t+x.val ∈ T → t+y.val ∈ T := by
    induction p with
    | nil => exact fun h => h
    | @cons x z y h p ih =>
      exact fun hx => ih (step (x := x.val) (y := z.val) h z.property hx)
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (mem_shiftS_iff (d := d)).mp hy
    obtain ⟨p,_⟩ := hS.2.exists_isPath ⟨a,ha⟩ ⟨x,hx⟩
    exact along p hta
  · have hc := congrArg Finset.card hP
    rw [fourPattern_card hL hS,fourPattern_card hL hT] at hc
    have hm : (Spin.shiftS (d := d) t S).card = S.card := Finset.card_map _
    rw [hm]
    exact hc.symm.le

/-- The residue pattern is a complete invariant of the four-shift
orbit of a connected support of size one, two or three. -/
theorem fourPattern_eq_iff (hL : 4 ∣ L) {S T : SetOfSites d L}
    (hS : Perturbation.Supported (d := d) 3 S)
    (hT : Perturbation.Supported (d := d) 3 T) :
    fourPattern (d := d) hL S = fourPattern (d := d) hL T ↔
      ∃ t : V d L, fourShift (d := d) t ∧ Spin.shiftS (d := d) t S = T := by
  constructor
  · intro hP
    obtain ⟨a⟩ := hS.2.nonempty
    have ha : siteModFour (d := d) hL a.val ∈ fourPattern (d := d) hL T := by
      rw [← hP]
      exact Finset.mem_image_of_mem _ a.property
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp ha
    have ht := fourShift_sub_of_siteModFour_eq hL he
    refine ⟨b-a.val,ht,shift_eq_of_anchor hL hS hT hP ht (a := a.val) a.property ?_⟩
    rw [sub_add_cancel]
    exact hb
  · rintro ⟨t,ht,rfl⟩
    exact (fourPattern_shift hL t ht S).symm

/-- A nonzero four-shift moves a short connected support off itself. -/
lemma disjoint_fourShift (hL : 4 ∣ L) {S : SetOfSites d L}
    (hS : Perturbation.Supported (d := d) 3 S)
    {t : V d L} (ht : fourShift (d := d) t) (hne : t ≠ 0) :
    Disjoint S (Spin.shiftS (d := d) t S) := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨y,hy,rfl⟩ := (mem_shiftS_iff (d := d)).mp hx'
  have he : t+y = y := eq_of_siteModFour_eq hL (siteModFour_add hL ht y)
    ((short_support_dist hS hx hy).trans (by norm_num))
  exact hne (add_right_cancel (he.trans (zero_add y).symm))

/-- The palette depends only on the dimension. Including the empty
pattern supplies a default color for larger supports. -/
abbrev SmallPattern (d : Dim) := {P : SetOfSites d 4 // P.card ≤ 3}

def colorCount (d : Dim) : ℕ := Fintype.card (SmallPattern d)

lemma colorCount_pos (d : Dim) : 0 < colorCount d := by
  unfold colorCount
  exact Fintype.card_pos_iff.mpr ⟨⟨∅,by simp⟩⟩

def encodePattern (d : Dim) (P : SetOfSites d 4) : Fin (colorCount d) :=
  Fintype.equivFin (SmallPattern d)
    (if h : P.card ≤ 3 then ⟨P,h⟩ else ⟨∅,by simp⟩)

/-- A total coloring, invariant under four-shifts on all site sets. -/
def supportColor (hL : 4 ∣ L) (S : SetOfSites d L) : Fin (colorCount d) :=
  encodePattern d (fourPattern (d := d) hL S)

omit [NeZero L] in
lemma supportColor_shift (hL : 4 ∣ L) (t : V d L)
    (ht : fourShift (d := d) t) (S : SetOfSites d L) :
    supportColor (d := d) hL (Spin.shiftS (d := d) t S) =
      supportColor (d := d) hL S := by
  unfold supportColor
  rw [fourPattern_shift hL t ht S]

theorem supportColor_eq_iff (hL : 4 ∣ L) {S T : SetOfSites d L}
    (hS : Perturbation.Supported (d := d) 3 S)
    (hT : Perturbation.Supported (d := d) 3 T) :
    supportColor (d := d) hL S = supportColor (d := d) hL T ↔
      ∃ t : V d L, fourShift (d := d) t ∧ Spin.shiftS (d := d) t S = T := by
  rw [← fourPattern_eq_iff hL hS hT]
  constructor
  · intro he
    have hs : (fourPattern (d := d) hL S).card ≤ 3 :=
      (fourPattern_card hL hS).le.trans hS.1
    have ht : (fourPattern (d := d) hL T).card ≤ 3 :=
      (fourPattern_card hL hT).le.trans hT.1
    unfold supportColor encodePattern at he
    rw [dite_eq_left hs,dite_eq_left ht] at he
    exact congrArg (fun P : SmallPattern d => P.val)
      ((Fintype.equivFin (SmallPattern d)).injective he)
  · exact fun he => congrArg (encodePattern d) he

/-- Distinct short connected supports of one color can occur together
in a disjoint circuit layer. -/
theorem disjoint_of_supportColor_eq (hL : 4 ∣ L) {S T : SetOfSites d L}
    (hS : Perturbation.Supported (d := d) 3 S)
    (hT : Perturbation.Supported (d := d) 3 T)
    (he : supportColor (d := d) hL S = supportColor (d := d) hL T)
    (hne : S ≠ T) : Disjoint S T := by
  obtain ⟨t,ht,rfl⟩ := (supportColor_eq_iff hL hS hT).mp he
  apply disjoint_fourShift hL hS ht
  intro hz
  apply hne
  rw [hz]
  ext x
  rw [mem_shiftS_iff (d := d)]
  simp

/-- Uniform finite coloring by translation orbits on every torus
whose side is divisible by four. Connectedness in `Supported`
includes nonemptiness. -/
theorem finite_colors (d : Dim) :
    ∃ K : ℕ, ∀ L : ℕ, ∀ [NeZero L], 4 ∣ L →
      ∃ col : SetOfSites d L → Fin K,
        (∀ t : V d L, fourShift (d := d) t → ∀ S,
          col (Spin.shiftS (d := d) t S) = col S) ∧
        ∀ S T : SetOfSites d L, Perturbation.Supported (d := d) 3 S →
          Perturbation.Supported (d := d) 3 T → col S = col T →
          ∃ t : V d L, fourShift (d := d) t ∧ Spin.shiftS (d := d) t S = T := by
  refine ⟨colorCount d,?_⟩
  intro L inst hL
  refine ⟨supportColor (d := d) hL,?_,?_⟩
  · intro t ht S
    exact supportColor_shift hL t ht S
  · intro S T hS hT he
    exact (supportColor_eq_iff hL hS hT).mp he

end Circuit

end FromZero
