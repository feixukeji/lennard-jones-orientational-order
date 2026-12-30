import Orient.Swap.Lifts
import Orient.Swap.Mass
import Mathlib.MeasureTheory.Integral.Pi

/-! Basic estimates for (6.1), uniform in all separated sectors of bounded
cardinality. In particular the kernel never samples an unseparated cloud. -/
noncomputable section
open LJ LJ.Local Orient.Concrete MeasureTheory Set Filter
open scoped Classical
namespace Orient.Swap

variable {η L b : ℝ} {V : Correction} {a : Params}

lemma single_bound (sm : small η L b V) {X : Cloud} (hs : separated none η X)
    {u : Plane × Bits} (hu : u ∈ X) : |V none X - V none (X.erase u)| ≤ b := by
  let e := X.equivFin.symm
  let f := fun i => (e i).val
  let x := fun i => (f i).1
  let σ := fun i => (f i).2
  let i := e.symm ⟨u,hu⟩
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have eq : Finset.univ.image f = X := by
    ext w
    rw [Finset.mem_image]
    exact ⟨fun ⟨v,_,h⟩ => h ▸ (e v).property,
      fun h => ⟨e.symm ⟨w,h⟩,Finset.mem_univ _,by simp [f]⟩⟩
  have hi : f i = u := by simp [f,i]
  have g := sm.2.2 1 le_rfl (by decide) none rfl X.card x σ (fun _ => (i,none))
    ⟨fun j k n => hs _ (e j).property _ (e k).property (inj.ne n),
      fun j k n => (n (Subsingleton.elim _ _)).elim⟩
  have t : tree none x (fun _ : Fin 1 => (i,none)) = 1 := by
    simp [tree,Finset.filter_singleton]
  rw [t,mul_one] at g
  change |V none (Finset.univ.image f) - V none ((Finset.univ.erase i).image f)| ≤ b at g
  rwa [Finset.image_erase inj,eq,hi] at g

lemma plane_bound (sm : small η L b V) {X : Cloud} (hs : separated none η X) :
    |V none X| ≤ X.card * |b| := by
  induction X using Finset.induction_on with
  | empty => simp [sm.1.1]
  | @insert u X hu ih =>
    have h := single_bound sm hs (Finset.mem_insert_self u X)
    rw [Finset.erase_insert hu] at h
    have h' := ih fun x hx y hy => hs _ (Finset.mem_insert_of_mem hx)
      _ (Finset.mem_insert_of_mem hy)
    rw [Finset.card_insert_of_notMem hu,Nat.cast_succ,add_mul,one_mul]
    linarith [abs_sub_abs_le_abs_sub (V none (insert u X)) (V none X),le_abs_self b]

lemma pair_bound (w : Window) (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, η ≤ t → |Gen.V w.m w.n t| ≤ K := by
  have hn : 0 < w.n := by linarith [w.hn]
  have hm : 0 < w.m := hn.trans w.hm
  have hd := sub_pos.mpr w.hm
  refine ⟨(w.n*η^(-w.m) + w.m*η^(-w.n))/(w.m-w.n),by positivity,fun t ht => ?_⟩
  have ht' := hη.trans_le ht
  rw [Gen.V,abs_div,abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hη ht (by linarith)) hn.le
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hη ht (by linarith)) hm.le

lemma energy_bound (sm : small a.η L b V) (hη : 0 < a.η) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X, separated none a.η X → X.card ≤ N → |planeH a V X| ≤ K := by
  obtain ⟨M,hm,h⟩ := pair_bound a.w hη
  refine ⟨|-a.β/2| * (N*(N*M)) + N * |b|,by positivity,fun X hs hN => ?_⟩
  have hn : (X.card:ℝ) ≤ N := by exact_mod_cast hN
  unfold planeH
  refine (abs_add_le _ _).trans (add_le_add ?_
    ((plane_bound sm hs).trans (mul_le_mul_of_nonneg_right hn (abs_nonneg _))))
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (N:ℝ)*M) fun x hx => ?_).trans
    (by simpa using mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (N:ℝ)*M))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hn' : ((X.erase x).card:ℝ) ≤ N := (Nat.cast_le.mpr (Finset.card_erase_le ..)).trans hn
  refine (Finset.sum_le_sum (g := fun _ => M) fun y hy => h _
    (hs x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm).le).trans ?_
  simpa using mul_le_mul_of_nonneg_right hn' hm

lemma kernel_bound {ι : Type} [Fintype ι] {r K : ℝ} (hr : 0 < r) (hk : 0 ≤ K)
    (f : (ι → Plane) → ℝ) (h : ∀ u, (∀ i, ‖u i‖ ≤ r) → |f u| ≤ K) :
    |∫ u : ι → Plane, (∏ i, kernel r (u i) / (∫ x, kernel r x)) * f u| ≤ K := by
  let q := fun y => kernel r y / (∫ x, kernel r x)
  have kn : 0 ≤ kernel r := by intro y; unfold kernel stepFn; split <;> positivity
  have qn : 0 ≤ q := fun y => div_nonneg (kn y) (integral_nonneg kn)
  have qi : Integrable q := by
    by_cases he : (∫ x, kernel r x) = 0
    · simp [q,he]
    exact (Integrable.of_integral_ne_zero he).div_const _
  have eq : (∫ x, q x) ∈ Icc (0:ℝ) 1 := by
    refine ⟨integral_nonneg qn,?_⟩
    unfold q
    rw [integral_div]
    by_cases he : (∫ x, kernel r x) = 0 <;> simp [he]
  have ip : Integrable (fun u : ι → Plane => ∏ i, q (u i)) :=
    Integrable.fintype_prod (f := fun _ => q) (μ := fun _ => volume) fun _ => qi
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (ip.mul_const K) ?_).trans ?_
  · filter_upwards with u
    change ‖(∏ i, q (u i)) * f u‖ ≤ (∏ i, q (u i)) * K
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Finset.prod_nonneg fun i _ => qn (u i))]
    by_cases hu : ∀ i, ‖u i‖ ≤ r
    · exact mul_le_mul_of_nonneg_left (h u hu) (Finset.prod_nonneg fun i _ => qn _)
    push Not at hu
    obtain ⟨i,hi⟩ := hu
    have e : q (u i) = 0 := by
      have l : ¬ 0 < 1-‖u i‖^2/r^2 := not_lt.mpr <| sub_nonpos.mpr <|
        (one_le_div (by positivity)).mpr (by nlinarith)
      simp only [q,kernel,stepFn,l,↓reduceIte,zero_div]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) e,zero_mul,zero_mul]
  rw [integral_mul_const,integral_fintype_prod_volume_eq_pow]
  exact mul_le_of_le_one_left hk (pow_le_one₀ eq.1 eq.2)

def dilate (z : Plane) (t : ℝ) (I : Cloud) (u : I → Plane) (B : Cloud) : Cloud :=
  (Finset.univ.filter fun i : I => i.val ∈ B).image fun i =>
    (z + (1+t) • (i.val.1-z) + u i,i.val.2)

lemma dilate_sep {t : ℝ} (ht : 0 < t) (hη : 0 < η) (z : Plane) {I : Cloud}
    (hs : separated none η I) {u : I → Plane} (hu : ∀ i, ‖u i‖ ≤ η*t/8) (B : Cloud) :
    separated none η (dilate z t I u B) := by
  intro x hx y hy ne
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy
  have sep : η < ‖i.val.1-k.val.1‖ := hs _ i.property _ k.property
    (fun h => ne (by rw [show i = k from Subtype.ext h]))
  change η < ‖z + (1+t) • (i.val.1-z) + u i - (z + (1+t) • (k.val.1-z) + u k)‖
  rw [add_sub_add_comm,add_sub_add_left_eq_sub,← smul_sub,sub_sub_sub_cancel_right]
  have e := norm_sub_le ((1+t) • (i.val.1-k.val.1) + (u i-u k)) (u i-u k)
  rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg (by positivity)] at e
  nlinarith [hu i,hu k,norm_sub_le (u i) (u k)]

lemma dilate_card (z : Plane) (t : ℝ) (I : Cloud) (u : I → Plane) (B : Cloud) :
    (dilate z t I u B).card ≤ I.card := by
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  simp

lemma convolve_bound {N R : ℕ} (hR : 0 < R) (hη : 0 < a.η) {K : ℝ} (hk : 0 ≤ K)
    (H : ∀ X, separated none a.η X → X.card ≤ N → |planeH a V X| ≤ K)
    (z : Plane) {C A : Cloud} (hs : separated none a.η (C ∪ A)) (hN : (C ∪ A).card ≤ N) :
    |convolve a V R z C A| ≤ K + K := by
  let I := C ∪ A
  let t := 1/(R:ℝ)^6
  let Y := dilate z t I
  exact kernel_bound (r := a.η / (8*(R:ℝ)^6)) (by positivity) (by positivity)
    (fun u => planeH a V (Y u I) - planeH a V (Y u C)) fun u hu => by
      have hu' : ∀ i, ‖u i‖ ≤ a.η*t/8 := fun i => (hu i).trans_eq (by unfold t; ring)
      have h (B) := H (Y u B) (dilate_sep (by unfold t; positivity) hη z hs hu' B)
        ((dilate_card ..).trans hN)
      exact (abs_sub _ _).trans (add_le_add (h I) (h C))

lemma average_bound {ι : Type} {I : Finset ι} {p : ι → ℝ} {f : Finset ι → ℝ}
    {K : ℝ} (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) (h : ∀ A ⊆ I, |f A| ≤ K) :
    |average I p f| ≤ K := by
  let w := fun A : Finset ι => ∏ i ∈ I, if i ∈ A then p i else 1-p i
  have hw (A) : 0 ≤ w A := Finset.prod_nonneg fun i _ => by
    split
    · exact (hp _).1
    exact sub_nonneg.mpr (hp _).2
  have eq : ∑ A ∈ I.powerset, w A = 1 := by
    have e := Finset.prod_add p (fun i => 1-p i) I
    simp only [add_sub_cancel,Finset.prod_const_one] at e
    refine Eq.trans (Finset.sum_congr rfl fun A ha => ?_) e.symm
    have sub := Finset.mem_powerset.mp ha
    unfold w
    rw [← Finset.prod_sdiff sub,mul_comm]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => ite_eq_left hi)
      (Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_sdiff.mp hi).2)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun A => w A * K) fun A ha => ?_).trans_eq (by rw [← Finset.sum_mul,eq,one_mul]))
  change |w A*f A| ≤ _
  rw [abs_mul,abs_of_nonneg (hw A)]
  exact mul_le_mul_of_nonneg_left (h A (Finset.mem_powerset.mp ha)) (hw A)

end Orient.Swap
