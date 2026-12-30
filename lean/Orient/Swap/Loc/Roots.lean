import Orient.Swap.Loc.Align
import Orient.Swap.Loc.Channels

/-! The wall estimates for the fitted field apply to the chart actually
used by the bits, including the retained roots and the frozen spacing. -/
noncomputable section
open LJ LJ.Local Set Filter Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {ν : Channel} {A : Cloud}
  {F : Patch} {x : Plane × Bits}

lemma completion_dom {o : Bool} (g : F ∈ completions a j p ν A o) :
    ∀ y ∈ ν.2.1 ∪ A, y.1 ∈ p.domain := by
  intro y hy
  rcases Finset.mem_union.mp hy with h|h
  · exact (g.2.2.2.2.1 _ h).1
  exact (g.2.2.2.1 _ h).1

lemma refill_stars {l : ℕ → ℝ} (g : F ∈ completions a j p ν A false)
    (t : refillTerm a l j p ν A F ≠ 0) :
    RefillStars a (l j) (patch (a.R j) false) F (support p (ν.2.1 ∪ A)) := by
  refine ⟨?_,Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul t))⟩
  intro v hv
  obtain ⟨y,hy,e,_⟩ := g.2.2.2.2.2.2.1 v hv
  rw [← e]
  exact in_support hy (completion_dom g _ hy) _

lemma interior_root (hη : 0 < a.η) (g : F ∈ completions a j p ν A false)
    (hx : x ∈ A) :
    ∃ v ∈ patch (a.R j) false, rad v < 5*a.R j ∧ F v = liftAt p ν.1 x.1 := by
  obtain ⟨v,hv,e⟩ := g.2.2.2.2.2.2.2.1 rfl x hx
  obtain ⟨y,hy,e',mem,_⟩ := g.2.2.2.2.2.2.1 v (Finset.mem_union_left _ hv)
  have yx : y.1 = x.1 := by
    rw [← wrap_liftAt ν.1 (completion_dom g y hy),e',e,wrap_liftAt _ (g.2.2.2.1 _ hx).1]
  have same : y = x := by
    by_contra ne
    have d := (g.1 _ hy _ (Finset.mem_union_right _ hx) ne).trans_le (sep_norm ..)
    rw [yx,sub_self,norm_zero] at d
    exact hη.not_ge d.le
  exact ⟨v,hv,mem.mp (same.symm ▸ hx),e⟩

lemma all_roots (hη : 0 < a.η) (g : F ∈ completions a j p ν A false)
    (hx : x ∈ A ∪ retained a j p ν) :
    ∃ v, 4*rad v ≤ 21*a.R j ∧ ∃ d, F v+p.shift d = x.1 := by
  have root : ∃ v, 4*rad v ≤ 21*a.R j ∧ F v = liftAt p ν.1 x.1 := by
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨v,_,lo,e⟩ := interior_root hη g h
      exact ⟨v,by omega,e⟩
    obtain ⟨_,v,mem,le,e⟩ := Finset.mem_filter.mp h
    exact ⟨v,by omega,by rw [g.2.2.2.2.2.1 _ mem,e]⟩
  obtain ⟨v,hv,e⟩ := root
  rw [liftAt] at e
  exact ⟨v,hv,_,(eq_sub_iff_add_eq.mp e)⟩

theorem walls_of_chart (rs : RefillScale a) (n : Numeric a) (v : a.Valid)
    (sc : SpokeScale (wider a)) (sp : (run a U).Spaced j) (hL : a.η ≤ p.L)
    (g : F ∈ completions a j p ν A false) (t : refillTerm a (run a U).spacing j p ν A F ≠ 0)
    (room : ChartRoom a j F) :
    WallRoom (run a U) j p (ν.2.1 ∪ A) (A ∪ retained a j p ν) := by
  intro x hx k hk _ z hz
  change k ≤ a.topBit j at hk
  have birth_le : birth a k ≤ j := by
    unfold birth
    split
    · exact Nat.find_min' _ hk
    exact Nat.zero_le _
  obtain ⟨w,hw,d,e⟩ := all_roots v.2.2.1 g hx
  have inc (u) (hu : hex u ≤ 4*2^k) : w+u ∈ patch (a.R j) false := by
    have b := test_size rs n hk
    have l : rad u ≤ 4*2^k := (le_max_left _ _).trans hu
    rw [refill_patch]
    simp [rad] at hw l ⊢
    omega
  have len := selected_lengths sc v.2.2.2.2.2.2.1 (spacing_range v sp le_rfl)
    (spacing_range v sp birth_le) g.1 hL (refill_stars g t) inc d e
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  rcases len y hy with rfl|h
  · have r := rs.one n j
    change Real.sqrt (2^k)*0/a.b ≤ 1-1/(4*a.R j)
    rw [mul_zero,zero_div]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (by linarith) |>.trans (by norm_num))
  exact room w hw k hk y h

end Orient.Swap
