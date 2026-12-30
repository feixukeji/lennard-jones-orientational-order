import Order.StripRefillCompletion
import Orient.Swap.Loc.Transition
import Orient.Swap.Loc.Physical
import Orient.Rec.Entropy

/-! Strict wall bounds for the prescribed refill, including every retained root. -/
noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Swap.Str.Prescribed
open Concrete

variable {a : Params} {U : Correction} {j k : ℕ} {l : ℕ → ℝ} {p q : Period}
  {ν : Channel} {A B X : Cloud} {F Y Z : Patch} {v u : Lattice}

private lemma lengths_local (eq : ∀ u, hex u ≤ 4*2^k → F (v+u) = Y (v+u)) :
    lengths F v k = lengths Y v k := by
  unfold lengths
  exact List.map_congr_left fun _ ht => congrArg frob
    (test_local (F := fun u => F (v+u)) (G := fun u => Y (v+u)) eq ht)

private lemma radius_step (hu : hex u ≤ 4*2^k) :
    rad (v+u) ≤ rad v+4*2^k ∧ rad v ≤ rad (v+u)+4*2^k := by
  have b : rad u ≤ 4*2^k := (le_max_left _ _).trans hu
  simp only [rad,Prod.fst_add,Prod.snd_add] at b ⊢
  omega

private lemma root_strict (h : Joined a j l p ν B F Y)
    (eq : ∀ v, rad v < 5*a.R j → Y v = physical a j (l j) p ν Z v)
    (mid : middleStrict a j Z)
    (inner : ∀ v, 2*rad v < 3*a.R j → ∀ k ≤ a.topBit j, ∀ z ∈ scaled a Z v k, z < 1)
    (hv : 4*rad v ≤ 21*a.R j) (hk : k ≤ a.topBit j)
    (inc : ∀ u, hex u ≤ 4*2^k → v+u ∈ patch (a.R j) false)
    (y : ℝ) (hy : y ∈ lengths (pad (a.R j) Y) v k) : √(2^k)*y/a.b < 1 := by
  have scale : 2^k ≤ a.scale j := Nat.pow_le_pow_right (by decide) hk
  have active := h.src.size.active
  by_cases m : 4*rad v < 19*a.R j
  · have strict : ∀ z ∈ scaled a Z v k, z < 1 := by
      rcases lt_or_ge (2*rad v) (3*a.R j) with low|low
      · exact inner v low k hk
      exact mid v ⟨low,m⟩ k hk
    have same : lengths (pad (a.R j) Y) v k = lengths (physical a j (l j) p ν Z) v k := by
      refine lengths_local fun u hu => (pad_eq (inc u hu)).trans (eq _ ?_)
      have := (radius_step (v := v) hu).1
      omega
    rw [scaled_physical (j := j) (l j) p ν,← same] at strict
    exact strict _ (List.mem_map.mpr ⟨y,hy,rfl⟩)
  have same : lengths (pad (a.R j) Y) v k = lengths F v k := by
    refine lengths_local fun u hu => (pad_eq (inc u hu)).trans (h.fixed _ ?_)
    have := (radius_step (v := v) hu).2
    omega
  rw [same] at hy
  have rp : 0 < (a.R j:ℝ) := Nat.cast_pos.mpr h.src.rp
  exact (old_wall rp h.src.reg (by omega) (by omega) hk y hy).trans_lt
    (sub_lt_self _ (by positivity))

private lemma selected_strict (c : End.Context a U j p q ν) (rs : RefillScale a)
    (sw : SpokeScale (wider a)) (h : Joined a j (run a U).spacing p ν B F Y)
    (ins : Interior (a.R j) p ν.1 Y A)
    (eq : ∀ v, rad v < 5*a.R j → Y v = physical a j ((run a U).spacing j) p ν Z v)
    (mid : middleStrict a j Z)
    (inner : ∀ v, 2*rad v < 3*a.R j → ∀ k ≤ a.topBit j, ∀ z ∈ scaled a Z v k, z < 1)
    {x : Plane × Bits} (hx : x ∈ A ∪ retained a j p ν) (hk : k ≤ a.topBit j) :
    ∀ z ∈ (run a U).args p (ν.2.1 ∪ A) x.1 k, z < 1 := by
  have g := h.pad_completion ins
  obtain ⟨w,hw,d,e⟩ := all_roots c.η g hx
  have inc (u) (hu : hex u ≤ 4*2^k) : w+u ∈ patch (a.R j) false := by
    have b := Swap.test_size rs c.num hk
    have := (radius_step (v := w) hu).1
    exact refill_patch.mpr (by omega)
  have born : birth a k ≤ j := by
    unfold birth
    split
    · exact Nat.find_min' _ hk
    exact Nat.zero_le _
  have len := selected_lengths sw c.test.τ.1 (spacing_range c.valid c.spaced le_rfl)
    (spacing_range c.valid c.spaced born) g.1 (period_bounds c.num c.scale c.hp).2.2.1
    (refill_stars g ((h.pad_unit ins).trans_ne one_ne_zero)) inc d e
  intro z hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  rcases len y hy with rfl|mem
  · change √(2^k)*0/a.b < 1
    simp
  exact root_strict h eq mid inner hw hk inc y mem

private lemma bit_pos {x : Plane × Bits} (off : k ∉ x.2)
    (strict : ∀ z ∈ (run a U).args p X x.1 k, z < 1) :
    0 < (run a U).bit p X x k := by
  let r := run a U
  have pos : 0 < r.survival p X x.1 k := by
    rw [Run.survival,Rec.wall_log _ strict]
    exact exp_pos _
  have le : r.survival p X x.1 k ≤ 1 := (survive _).2
  have gate : r.gate p X x.1 k ≤ 1 := min_le_left _ _
  rw [Run.bit,ite_eq_right off]
  exact pos.trans_le (le_sub_comm.mpr (mul_le_of_le_one_left (sub_nonneg.mpr le) gate))

lemma Joined.gamma_pos (h : Joined a j (run a U).spacing p ν B F Y)
    (c : End.Context a U j p q ν) (rs : RefillScale a) (sw : SpokeScale (wider a))
    (old : 0 < (run a U).old j p ν B) (ins : Interior (a.R j) p ν.1 Y A)
    (eq : ∀ v, rad v < 5*a.R j → Y v = physical a j ((run a U).spacing j) p ν Z v)
    (mid : middleStrict a j Z)
    (inner : ∀ v, 2*rad v < 3*a.R j → ∀ k ≤ a.topBit j, ∀ z ∈ scaled a Z v k, z < 1) :
    0 < (run a U).gamma j p ν A := by
  have g := h.pad_completion ins
  have hard := refill_hard c.valid c.test c.gap g ((h.pad_unit ins).trans_ne one_ne_zero)
  rw [Run.gamma,ite_eq_left ⟨g.1,g.2.1⟩,hard,mul_one]
  refine mul_pos (exp_pos _) (Finset.prod_pos fun x hx => Finset.prod_pos fun k hk => ?_)
  have level : k ≤ a.topBit j := Nat.le_of_lt_succ (mem_range.mp hk)
  refine bit_pos (x := x) ?_ (selected_strict c rs sw h ins eq mid inner hx level)
  rcases mem_union.mp hx with fresh|kept
  · simp [(ins.all _ fresh).2.1]
  exact retained_zero (l := (run a U).spacing) (A := B) c.η old kept level

end Orient.Swap.Str.Prescribed
