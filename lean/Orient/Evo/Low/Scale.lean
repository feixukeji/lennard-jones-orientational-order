import Orient.Evo.Low.Site

noncomputable section
open LJ LJ.Local Set Filter
open scoped Classical
namespace Orient.Evo.Low
open Concrete

def cut (R : ℝ) (M : ℕ) := Nat.log 2 ⌊(M:ℝ)/(8*R)⌋₊
def reserve (R : ℝ) := 2*errConst R + 1 + 64*(16*R)^2

structure Scale (R : ℝ) (M K : ℕ) : Prop where
  one : 1 ≤ R
  fit : 8*R*2^K ≤ M
  back : (M:ℝ) ≤ 16*R*2^K
  loss : (M:ℝ)^2 * (reserve R/((2:ℝ)^K)^4) ≤ 1/2

lemma scale_make {R : ℝ} {M : ℕ} (hR : 1 ≤ R) (m : 8*R ≤ M)
    (bound : 2*reserve R*(16*R)^4 ≤ (M:ℝ)^2) : Scale R M (cut R M) := by
  have r : 0 < R := by linarith
  have d : 1 ≤ (M:ℝ)/(8*R) := (one_le_div (by positivity)).mpr m
  have p : 0 < ⌊(M:ℝ)/(8*R)⌋₊ := Nat.floor_pos.mpr d
  have l := Nat.pow_log_le_self 2 p.ne'
  have fit : (2:ℝ)^cut R M ≤ (M:ℝ)/(8*R) := by
    refine le_trans ?_ (Nat.floor_le (by positivity))
    exact_mod_cast l
  have b : (M:ℝ)/(8*R) < 2^(cut R M+1) := by
    have u := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊(M:ℝ)/(8*R)⌋₊
    exact_mod_cast (Nat.floor_lt (by positivity : 0 ≤ (M:ℝ)/(8*R))).mp u
  have q : (M:ℝ) ≤ 16*R*2^cut R M := by
    rw [pow_succ,div_lt_iff₀ (by positivity)] at b
    linarith
  refine ⟨hR,by linarith [(le_div_iff₀ (by positivity : 0 < 8*R)).mp fit],q,?_⟩
  have w := pow_le_pow_left₀ (Nat.cast_nonneg _) q 4
  have t := mul_le_mul_of_nonneg_right bound (sq_nonneg (M:ℝ))
  have u : 0 < (16*R)^4 := by positivity
  rw [mul_pow] at w
  field_simp
  apply le_of_mul_le_mul_left _ u
  linarith

lemma cut_list {R : ℝ} {M : ℕ} (s : Scale R M (cut R M)) :
    (Finset.range (Nat.log 2 M+1)).filter (fun k => 8*R*2^k ≤ M) =
      Finset.range (cut R M+1) := by
  have r : 0 < R := by linarith [s.one]
  have kl : cut R M ≤ Nat.log 2 M := by
    apply Nat.le_log_of_pow_le (by decide)
    have t : (2:ℝ)^cut R M ≤ M := (le_mul_of_one_le_left (by positivity)
      (by linarith [s.one] : 1 ≤ 8*R)).trans s.fit
    exact_mod_cast t
  ext k
  rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range,Nat.lt_succ_iff,Nat.lt_succ_iff]
  constructor
  · rintro ⟨_,h⟩
    apply Nat.le_log_of_pow_le (by decide)
    apply Nat.le_floor
    push_cast
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact h
  intro h
  exact ⟨h.trans kl,(mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) (by positivity)).trans s.fit⟩

def Scales (a : Params) :=
  ∀ j, Scale (listRadius a) (a.M j) (cut (listRadius a) (a.M j))

lemma list_pos (w : Window) :
    0 < LJ.Exp.ell w.m w.n (right w) := by
  exact LJ.Exp.ell_pos (hn w) w.hm (zero_lt_one.trans
    (end_spec w (u := w.hi+1) (by linarith [w.he,w.hi_ge])).1)

lemma scales (w : Window) : ∀ᶠ a in table w, Scales a := by
  let R := 10+10/LJ.Exp.ell w.m w.n (right w)
  have r : 1 ≤ R := by
    have := list_pos w
    unfold R
    linarith [show 0 ≤ 10/LJ.Exp.ell w.m w.n (right w) by positivity]
  apply table_iff.mpr
  refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => ?_
  filter_upwards [knobs_large (by decide : 14 < 26) 0] with h hB
  filter_upwards [eventually_ge_atTop (8*R),eventually_ge_atTop (2*reserve R*(16*R)^4)]
    with β hr hβ
  intro t _ j
  let a := sample w q η L Ct ct h β t
  have b : 1 ≤ a.B := Nat.ceil_pos.mpr hB
  have z : 1 ≤ β := by linarith
  have m : β ≤ (a.M j:ℝ) := by
    have l : ⌈β^2⌉₊ ≤ a.M j :=
      (Nat.le_mul_of_pos_right _ (pow_pos b _)).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 100))
    exact le_trans (by nlinarith : β ≤ β^2) ((Nat.le_ceil _).trans (Nat.cast_le.mpr l))
  exact scale_make r (hr.trans m) (hβ.trans (by nlinarith : β ≤ (a.M j:ℝ)^2))

lemma list_covers {a : Params} (v : a.Valid) {t : ℝ} (ht : t ∈ Icc a.tlo a.thi) :
    2 ≤ listRadius a * LJ.Exp.ell a.w.m a.w.n t := by
  have u : 0 < t := by linarith [v.2.2.2.1,ht.1]
  have l := LJ.Exp.ell_pos (hn a.w) a.w.hm u
  have z := LJ.Exp.ell_pos (hn a.w) a.w.hm (u.trans_le ht.2)
  have m : LJ.Exp.ell a.w.m a.w.n a.thi ≤ LJ.Exp.ell a.w.m a.w.n t :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos u ht.2
      (neg_nonpos.mpr (by have := hn a.w; exact one_div_nonneg.mpr (by linarith))))
      (Gen.spacing_pos (hn a.w) a.w.hm).le
  unfold listRadius
  rw [add_mul]
  have q := mul_le_mul_of_nonneg_left m
    (show 0 ≤ 10/LJ.Exp.ell a.w.m a.w.n a.thi by positivity)
  rw [div_mul_cancel₀ _ z.ne'] at q
  linarith

end Orient.Evo.Low
