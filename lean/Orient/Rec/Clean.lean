import Orient.Rec.Hierarchy
import Orient.Rec.Deep

noncomputable section
open Set Filter LJ
open scoped Classical
namespace Orient.Rec
open Concrete.Code

variable {r : Run} {j i : ℕ} {p : Period} {X : Cloud} {N : ℕ → Finset Plane}

def LargeR (a : Params) :=
  ∀ i, 1024*(3*(a.buffer:ℝ)+20) ≤ a.R i ∧ (4096:ℝ)^4 ≤ a.R i

lemma large_R (w : Window) : ∀ᶠ a in table w, LargeR a := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  filter_upwards [knobs_large (by decide : 14 < 26) 1] with h hB
  filter_upwards [eventually_ge_atTop (1024*(3*(⌈h 1⌉₊:ℝ)+20)),
    eventually_ge_atTop ((4096:ℝ)^4)] with β b₁ b₂
  intro t _ i
  have g : 0 < ⌈h 14⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have le : β ≤ ((⌈β^2⌉₊*⌈h 14⌉₊^i:ℕ):ℝ) :=
    le_trans (by nlinarith : β ≤ β^2) ((Nat.le_ceil _).trans
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (pow_pos g _))))
  exact ⟨b₁.trans le,b₂.trans le⟩

lemma small_bit {a : Params} (h : LargeR a) {k : ℕ} (hk : k ≤ a.topBit i) :
    4096*2^k ≤ a.R i := by
  let t := (a.R i:ℝ)
  have lt : 0 < t := lt_of_lt_of_le (by norm_num) (h i).2
  have le : 4096 ≤ t^(1/4:ℝ) := by
    have u := Real.rpow_le_rpow (by norm_num) (h i).2 (by norm_num : (0:ℝ) ≤ 1/4)
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4096)] at u
    norm_num at u
    exact u
  have one : 1 ≤ t^(3/4:ℝ) := Real.one_le_rpow
    (le_trans (by norm_num) (h i).2) (by norm_num)
  have e : 2^k ≤ ⌊t^(3/4:ℝ)⌋₊ :=
    (Nat.pow_le_pow_right (by decide) hk).trans
      (Nat.pow_log_le_self _ (Nat.floor_pos.mpr one).ne')
  have u : (2:ℝ)^k ≤ t^(3/4:ℝ) := by
    exact le_trans (by exact_mod_cast e) (Nat.floor_le (by positivity))
  have z := mul_le_mul le u (by positivity) (by positivity)
  rw [← Real.rpow_add lt,show (1/4:ℝ)+3/4 = 1 by norm_num,Real.rpow_one] at z
  unfold t at z
  exact_mod_cast z

lemma selected_close (hx : r.admissible j p X) (hb : 1 < r.a.B) (hr : LargeR r.a)
    (hij : i ≤ j) {a : Plane × Bits} (ha : a ∈ X) {k : ℕ} (hk : k ≤ r.a.topBit i)
    (h : k ∈ a.2) :
    ∃ y, (y,k) ∈ selections r j p X ∧ sepDist p a.1 y ≤ step r j i := by
  have ht := hk.trans (monotone_nat_of_le_succ (Concrete.top_mono hb) hij)
  obtain ⟨z,hz,t⟩ := bit_distance hx (selections_ok (γ := 1) hx) ha ht h
  refine ⟨z,hz,t.trans ?_⟩
  have e : (4096:ℝ)*2^k ≤ r.a.R i := by exact_mod_cast small_bit hr hk
  unfold step
  linarith [mul_le_mul_of_nonneg_right e (spacing_pos hx).le]

lemma clean_band (hx : r.admissible j p X) (hb : 1 < r.a.B) (hr : LargeR r.a)
    (h : Hierarchy p (step r j) (active r j p X) N) (hij : i ≤ j) {x : Plane}
    (hc : x ∈ clean r j p X N i) (a : Plane × Bits) (ha : a ∈ X)
    (lo : 5*step r j i ≤ sepDist p x a.1) (hi : sepDist p x a.1 ≤ 131071*step r j i) :
    a.1 ∉ fixed r j p X ∧ (∀ k ≤ r.a.topBit i, k ∉ a.2) ∧
      Good (r.spacing j) (r.a.tol j) (Concrete.support p X) a.1 := by
  obtain ⟨hm,hc'⟩ := Finset.mem_filter.mp hc
  have ann (y : Plane) (hy : sepDist p a.1 y ≤ step r j i) : y ∈ band p (step r j i) x := by
    refine ⟨?_,by linarith [p.sep_triangle x a.1 y]⟩
    rw [p.sep_symm] at hy
    linarith [p.sep_triangle x y a.1]
  have no := ann a.1 (by rw [p.sep_self]; exact (h.pos i).le)
  refine ⟨?_,?_,?_⟩
  · intro he
    rcases Finset.mem_union.mp he with e|e
    · exact hc' _ e no
    obtain ⟨y,hy,g⟩ := (Finset.mem_filter.mp e).2
    apply h.no_active hm (Finset.mem_union_left _ hy)
    refine ann y (g.trans ?_)
    unfold step
    linarith [mul_le_mul_of_nonneg_right (hr i).1 (spacing_pos hx).le]
  · intro k hk hx'
    obtain ⟨y,hy,g⟩ := selected_close hx hb hr hij ha hk hx'
    exact hc' y (Finset.mem_image_of_mem Prod.fst hy) (ann _ g)
  · by_contra bad
    exact h.no_active hm (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst
      (Finset.mem_filter.mpr ⟨ha,bad⟩))) no

end Orient.Rec
