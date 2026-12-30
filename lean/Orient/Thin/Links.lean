import Orient.Thin.Spatial
import Orient.Thin.DiscreteOrder

/-! Absolute pair differences, including the cost of resampling a mark
shared by two rejection factors. -/
noncomputable section
open Finset Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical
namespace Orient.Thin.Cluster
variable {ι : Type*} {k : ℕ} {p : Period} {w : Window} {x y : Plane} {β η : ℝ}

lemma overlap_near {z : Args k} {u : ι → Plane} {i j : ι} (hne : i ≠ j)
    (h : ¬Disjoint (support η p z u i) (support η p z u j)) :
    d p (u i) (u j) < 4*η := by
  obtain ⟨a,ha,hb⟩ := Set.not_disjoint_iff.mp h
  rcases a with a|a
  · change d p (z a) (u i) < 2*η at ha
    change d p (z a) (u j) < 2*η at hb
    rw [d_symm] at ha
    linarith [d_triangle p (u i) (z a) (u j)]
  · exact (hne ((show a = i from ha).symm.trans hb)).elim

lemma potential_bounds (w : Window) : ∃ C : ℝ, 0 < C ∧ ∀ p : Period, 4 < p.L →
    ∀ x y, -(C * K6 p x y) ≤ fullSum w.m w.n p (x-y) ∧
      (1 ≤ d p x y → |fullSum w.m w.n p (x-y)| ≤ C * K6 p x y) := by
  have hn : 2 < w.n := by linarith [w.hn]
  obtain ⟨D,hD,hl,hu⟩ := V_bounds hn w.hm
  obtain ⟨C,hC,h⟩ := envelope_six
  refine ⟨D*C,by positivity,fun p hp x y => ?_⟩
  have he : D * envelope w.n p (x-y) ≤ D*C * K6 p x y := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (h p hp x y)) hD.le
    rcases eq_or_lt_of_le w.hn with e|h'
    · rw [e]
    exact envelope_antitone hp (by norm_num) h' _
  refine ⟨(neg_le_neg he).trans (full_lower hp hn w.hm hl _),fun hd => ?_⟩
  let f := fun v => Gen.V w.m w.n ‖x-y+p.shift v‖
  have hf (v) : ‖f v‖ ≤ D*kd w.n (x-y+p.shift v) := by
    rw [Real.norm_eq_abs]
    exact (hu _ (hd.trans (d_le _ _ _ v))).2
  have hg := (envelope_sum hp hn (x-y)).mul_left D
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf hg
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hf hg).trans ?_)
  rw [tsum_mul_left]; exact he

def interactionFactor (w : Window) (β : ℝ) (p : Period) (x y : Plane) :=
  Real.exp (-β * fullSum w.m w.n p (x-y))

def PairBudget (w : Window) (D : ℝ) :=
  ∀ {p : Period}, 4 < p.L → ∀ {β : ℝ}, 1 ≤ β → ∀ x y,
    let g := interactionFactor w β p x y
    let K := Real.exp (D*β) * K6 p x y
    |g-1| ≤ K ∧ (d p x y < 2 → |g|+1 ≤ K)

lemma exp_dominated {x : ℝ} (hx : 0 ≤ x) (hb : 1 ≤ β) : x ≤ Real.exp (x*β) :=
  (le_mul_of_one_le_right hx hb).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

lemma pair_budget (w : Window) : ∃ D : ℝ, 0 < D ∧ PairBudget w D := by
  obtain ⟨C,hC,h⟩ := potential_bounds w
  refine ⟨2*C+2*3^6,by positivity,fun {p} hp {β} hb x y => ?_⟩
  let V := fullSum w.m w.n p (x-y)
  let u := -β * V
  let D := 2*C+2*3^6
  let K := K6 p x y
  have hK : 0 < K := K6_pos _ _ _
  have hb' : 0 < β := by linarith
  obtain ⟨hV,hV'⟩ := h p hp x y
  have hu : u ≤ C*β*K := by
    unfold u V K
    linarith [mul_le_mul_of_nonneg_left hV hb'.le]
  have hue : u ≤ C*β := hu.trans (mul_le_of_le_one_right (by positivity) (K6_le_one _ _ _))
  change |Real.exp u - 1| ≤ Real.exp (D*β) * K ∧
    (d p x y < 2 → |Real.exp u|+1 ≤ Real.exp (D*β) * K)
  have hnear (hd : d p x y < 2) : |Real.exp u|+1 ≤ Real.exp (D*β) * K := by
    have h1 : 1 ≤ (3:ℝ)^6 * K := by
      unfold K K6
      have := d_nonneg p x y
      rw [← div_eq_mul_inv,one_le_div (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ Real.exp (C*β) := Real.one_le_exp_iff.mpr (by positivity)
    have h3 := exp_dominated (by norm_num : (0:ℝ) ≤ 2*3^6) hb
    rw [abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ 2 * Real.exp (C*β) := by linarith [Real.exp_le_exp.mpr hue]
      _ ≤ 2 * Real.exp (C*β) * (3^6 * K) := le_mul_of_one_le_right (by positivity) h1
      _ = (2*3^6 * Real.exp (C*β)) * K := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans ?_)
          hK.le
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by unfold D; nlinarith)
  refine ⟨?_,hnear⟩
  by_cases hd : d p x y < 2
  · simpa using (abs_sub (Real.exp u) 1).trans (by simpa using hnear hd :
      |Real.exp u|+|1| ≤ Real.exp (D*β) * K)
  have hle : C*β ≤ Real.exp (C*β) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hD : Real.exp (C*β) * Real.exp (C*β) ≤ Real.exp (D*β) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by unfold D; linarith)
  have h4 : Real.exp (C*β) * (C*β*K) ≤ Real.exp (D*β)*K := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans hD) hK.le
  refine le_trans ?_ h4
  rcases le_total 0 u with hu'|hu'
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hu'))]
    linarith [exp_mul_le hu' hue,mul_le_mul_of_nonneg_left hu (Real.exp_pos (C*β)).le]
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu'))]
  have hv : V ≤ C * K := (le_abs_self _).trans (hV' (by linarith))
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by positivity)))
  unfold u
  linarith [Real.add_one_le_exp (-β * V),mul_le_mul_of_nonneg_left hv hb'.le]

end Orient.Thin.Cluster
