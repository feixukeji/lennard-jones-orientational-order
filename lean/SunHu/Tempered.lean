import SunHu.Maximal

open LJ LJ.Local Finset MeasureTheory Filter Topology
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Maximal

def u (X : Config) (x : Site) := (N (X.shift (-intPt x)))^2
def bad (C : ℝ) (n : ℕ) := {X : Config | exceeds (u X) C n 0}

theorem tr (X : Config) (x y : Site) : u (X.shift (-intPt x)) y = u X (x+y) := by
  have e : intPt (x+y) = intPt x + intPt y := by
    ext i; fin_cases i <;> simp [intPt]
  rw [u,u,Config.shift_shift,e,neg_add]

theorem origin (y : Site) (n : ℕ) :
    y ∈ box 0 n ↔ -(n:ℤ) ≤ y.1 ∧ y.1 ≤ n ∧ -(n:ℤ) ≤ y.2 ∧ y.2 ≤ n := by
  simp [box,and_assoc]

theorem translate (X : Config) (x : Site) (i : ℕ) :
    ∑ y ∈ box 0 i, u (X.shift (-intPt x)) y = ∑ y ∈ box x i, u X y := by
  refine sum_bij (fun y _ => x+y) ?_ (fun _ _ _ _ h => add_left_cancel h) ?_
    (fun y _ => tr X x y)
  · intro y hy
    simp only [box,mem_product,mem_Icc,Prod.fst_add,Prod.snd_add,Prod.fst_zero,
      Prod.snd_zero] at *
    omega
  · intro y hy
    refine ⟨y-x,?_,add_sub_cancel _ _⟩
    simp only [box,mem_product,mem_Icc,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,
      Prod.snd_zero] at *
    omega

theorem bad_at (C : ℝ) (n : ℕ) (X : Config) (x : Site) :
    X.shift (-intPt x) ∈ bad C n ↔ exceeds (u X) C n x := by
  simp only [bad,Set.mem_ofPred_eq,exceeds,heavy,size,translate]

theorem meas_u (x : Site) : Measurable (fun X => u X x) :=
  (meas_N.comp (Config.measurable_shift' _)).pow_const _

theorem meas_bad (C : ℝ) (n : ℕ) : MeasurableSet (bad C n) := by
  change MeasurableSet {X : Config | ∃ i ≤ n, heavy (u X) C 0 i}
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  by_cases a : i ≤ n
  · simp only [a,true_and,heavy]
    exact measurableSet_lt measurable_const (Finset.measurable_sum _
      (f:=fun y X => u X y) fun y _ => meas_u y)
  · simp [a]

variable {P : Measure Config}

theorem weak (s : Stationary P) (m : Integrable (fun X => (N X)^2) P)
    {C : ℝ} (hc : 0 ≤ C) (n : ℕ) :
    C*P.real (bad C n) ≤ 16*(∫ X, (N X)^2 ∂P) := by
  let := s.prob
  let f := (bad C n).indicator (1 : Config → ℝ)
  let S := box 0 n
  let B := box 0 (2*n)
  have i : Integrable f P := (integrable_const _).indicator (meas_bad _ _)
  have mp (x) : MeasurePreserving (Config.shift (-intPt x)) P P :=
    ⟨Config.measurable_shift' _,s.shift _⟩
  have g (x) (_ : x ∈ S) : Integrable (fun X => f (X.shift (-intPt x))) P :=
    (mp x).integrable_comp_of_integrable i
  have h (x) (_ : x ∈ B) : Integrable (fun X => u X x) P :=
    (mp x).integrable_comp_of_integrable m
  have int (F : Config → ℝ) (a : Measurable F) (x : Site) :
      (∫ X, F (X.shift (-intPt x)) ∂P) = ∫ X, F X ∂P := by
    have e := integral_map (μ:=P) (mp x).measurable.aemeasurable a.aestronglyMeasurable
    rw [s.shift] at e
    exact e.symm
  have t (X : Config) : C*(∑ x ∈ S, f (X.shift (-intPt x))) ≤ 4*∑ y ∈ B, u X y := by
    have a (x) : f (X.shift (-intPt x)) = if exceeds (u X) C n x then 1 else 0 := by
      simp only [f,Set.indicator,bad_at,Pi.one_apply]
    simp_rw [a]
    rw [sum_boole]
    exact count hc (fun _ => sq_nonneg _) _
  have l := integral_mono ((integrable_finsetSum S g).const_mul C)
    ((integrable_finsetSum B h).const_mul 4) t
  rw [integral_const_mul,integral_const_mul,integral_finsetSum S g,integral_finsetSum B h] at l
  have j (x : Site) : ∫ X, u X x ∂P = ∫ X, (N X)^2 ∂P :=
    int _ (meas_N.pow_const _) x
  have a (x : Site) : ∫ X, f (X.shift (-intPt x)) ∂P = P.real (bad C n) :=
    (int f (measurable_one.indicator (meas_bad _ _)) x).trans (integral_indicator_one (meas_bad _ _))
  simp only [a,j,sum_const,nsmul_eq_mul] at l
  have z : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr ⟨_,center 0 n⟩
  have b : (B.card:ℝ) ≤ 4*S.card := expand 0 n
  apply le_of_mul_le_mul_left _ z
  linarith [mul_le_mul_of_nonneg_right b (integral_nonneg (μ:=P) fun X => sq_nonneg (N X))]




theorem square_count (X : Config) (x : Site) :
    X.meas (Local.square (intPt x) 1) = ENNReal.ofReal (N (X.shift (-intPt x))) := by
  have e : (X.shift (-intPt x)).meas (Local.square 0 1) =
      X.meas (Local.square (intPt x) 1) := by
    rw [←lintegral_indicator_one (measurableSet_square _ _),
      ←lintegral_indicator_one (μ:=X.meas) (measurableSet_square _ _),Config.meas_shift]
    apply lintegral_congr
    intro y
    have t : y + -intPt x ∈ Local.square 0 1 ↔ y ∈ Local.square (intPt x) 1 := by
      refine forall_congr' fun j => ?_
      simp only [PiLp.add_apply,PiLp.neg_apply,PiLp.zero_apply]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    simp only [Set.indicator,t,Pi.one_apply]
  rw [N_eq, ENNReal.ofReal_toReal (Low.GB.meas_square_ne_top _ _),e]

theorem weak_all (s : Stationary P) (m : Integrable (fun X => (N X)^2) P)
    {C : ℝ} (hc : 0 ≤ C) :
    C * P.real (⋃ n, bad C n) ≤ 16*(∫ X, (N X)^2 ∂P) := by
  let := s.prob
  have mon : Monotone (bad C) := by
    rintro i j h X ⟨r,l,a⟩
    exact ⟨r,l.trans h,a⟩
  have t := (ENNReal.tendsto_toReal (measure_ne_top P (⋃ n, bad C n))).comp
    (tendsto_measure_iUnion_atTop (μ:=P) mon)
  exact le_of_tendsto (t.const_mul C) (Eventually.of_forall (weak s m hc))

theorem tempered (s : Stationary P) (m : Integrable (fun X => (N X)^2) P) :
    ∀ᵐ X ∂P, Tempered X := by
  let := s.prob
  let A := {X : Config | ¬Tempered X}
  have sub (k : ℕ) : A ⊆ ⋃ n, bad k n := by
    intro X h
    by_contra b
    apply h
    refine ⟨k,?_⟩
    intro n
    have g : ¬heavy (u X) k 0 n := fun t =>
      b (Set.mem_iUnion.mpr ⟨n,n,le_rfl,t⟩)
    have e := le_of_not_gt g
    have f := ENNReal.ofReal_le_ofReal e
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => show 0 ≤ u X i from sq_nonneg _),size,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast] at f
    simp only [box,Prod.fst_zero,Prod.snd_zero,zero_sub,zero_add,u,
      ENNReal.ofReal_pow (count_nonneg _),←square_count X,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_one] at f
    exact f
  rw [ae_iff,←measureReal_eq_zero_iff]
  change P.real A = 0
  by_contra e
  have b := lt_of_le_of_ne (measureReal_nonneg (μ:=P) (s:=A)) (Ne.symm e)
  obtain ⟨k,hk⟩ := exists_nat_gt (16*(∫ X, (N X)^2 ∂P)/P.real A)
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left
    (measureReal_mono (sub k)) (Nat.cast_nonneg k)).trans
    (weak_all s m (Nat.cast_nonneg _)))) ((div_lt_iff₀ b).mp hk)

end SunHu.Maximal

