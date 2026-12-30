import Orient.Design.Calibration
import Orient.Design.Spacing

noncomputable section
open Set Filter Topology LJ LJ.Exp
namespace Orient.Concrete

-- (spacingeq) uniqueness even if the selected root is an interval endpoint.
lemma root_unique {r : Run} {i j : ℕ} (v : r.a.Valid) (a : Numeric r.a)
    (h : FreeEnergy r j) (hi : i ≤ j) {x y : ℝ} (hx : x ∈ Icc r.a.tlo r.a.thi)
    (hy : y ∈ Icc r.a.tlo r.a.thi) (ex : equation r i x = 0) (ey : equation r i y = 0) :
    x = y := by
  have g := (response_at v a h hi hx).2.1 y hy
  let M := Exp.muT r.a.w.m r.a.w.n
  have e : r.response i x-r.response i y = r.a.β*(M x-M y) := by
    unfold equation at ex ey
    unfold M
    linarith
  rw [e,abs_mul,abs_of_pos (show 0 < r.a.β by linarith [a.cold,a.big])] at g
  have m : M x = M y := by
    by_contra ne
    exact (not_lt_of_ge g) (mul_lt_mul_of_pos_right
      (by linarith [a.big,a.cold] : r.a.C < r.a.β) (abs_sub_pos.mpr ne))
  have one := v.2.2.2.1
  have z := exists_unique_t (hn r.a.w) r.a.w.hm
    (μ := M y) (by
      have u := muT_rate (hn r.a.w) r.a.w.hm (s := 1) le_rfl (one.le.trans hy.1)
      rw [muT_one (hn r.a.w) r.a.w.hm] at u
      have p := mul_pos (mul_pos (abs_e (hn r.a.w) r.a.w.hm).2
        (show 0 < r.a.w.m/2 by linarith [r.a.w.hm,r.a.w.hn])) (sub_pos.mpr (one.trans_le hy.1))
      unfold M
      linarith)
  exact z.unique ⟨one.trans_le hx.1,m⟩ ⟨one.trans_le hy.1,rfl⟩

-- (4.1) the reference period supports every earlier stage, including thinning at j=0.
def Available (a : Params) :=
  ∀ j, ∀ t ∈ Icc a.tlo a.thi,
    let L := a.M j * ell a.w.m a.w.n t
    a.Linit ≤ L ∧ ∀ i < j, a.radius i ≤ L

lemma available_of_bounds {a : Params} {K : ℝ} (k : 0 < K)
    (pos : ∀ t ∈ Icc a.tlo a.thi, 1 ≤ K*ell a.w.m a.w.n t)
    (h : a.Linit*K ≤ a.β^2)
    (b : 1 < a.B) (s : a.Lstar*K ≤ a.B) : Available a := by
  intro j t ht
  have g := pos t ht
  have mono : Monotone a.R := fun _ _ h' => Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega : 0 < a.B) h')
  have hj : (a.R j : ℝ) ≤ a.M j := by
    simp only [Params.M,Nat.cast_mul,Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α := ℝ) (a.R j)]
  have bound {x : ℝ} (e : x*K ≤ a.M j) : x ≤ a.M j * ell a.w.m a.w.n t := by
    rw [← mul_le_mul_iff_left₀ k]
    linarith [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) (a.M j))]
  constructor
  · apply bound
    have le : ⌈a.β^2⌉₊ ≤ a.R j := by simpa [Params.R] using mono (Nat.zero_le j)
    exact h.trans ((Nat.le_ceil _).trans ((Nat.cast_le.mpr le).trans hj))
  intro i hi
  apply bound
  have le : (a.R (i+1):ℝ) ≤ a.R j := Nat.cast_le.mpr (mono hi)
  refine le_trans ?_ (le.trans hj)
  rw [show a.R (i+1) = a.R i * a.B by simp [Params.R,pow_succ,mul_assoc],Nat.cast_mul]
  unfold Params.radius
  linarith [mul_le_mul_of_nonneg_right s (Nat.cast_nonneg (α := ℝ) (a.R i))]

theorem available (w : Window) : ∀ᶠ a in table w, Available a := by
  obtain ⟨K₀,hK⟩ := interval w
  let K := max 1 K₀
  have k : 0 < K := lt_max_of_lt_left one_pos
  apply table_iff.mpr
  refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => ?_
  have s := after (by decide : 14 < 26) (fun h => h 11 * K)
    (by intro h j hj x; simp [Function.update_of_ne (by omega : 11 ≠ j)])
  filter_upwards [s,knobs_large (by decide : 14 < 26) 2] with h hs hb
  filter_upwards [eventually_ge_atTop (L*K),eventually_ge_atTop (1:ℝ)] with β hβ hβ'
  intro t _
  refine available_of_bounds k (hK K (le_max_right _ _)).pos ?_ ?_ ?_
  · change L*K ≤ β^2
    nlinarith
  · change 1 < ⌈h 14⌉₊
    exact_mod_cast (show (1:ℝ) < ⌈h 14⌉₊ by linarith [Nat.le_ceil (h 14)])
  exact hs.le.trans (Nat.le_ceil _)

end Orient.Concrete
