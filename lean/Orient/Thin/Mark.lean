import Orient.Thin.Move

/-! Pointwise gradient estimate with a single marked rejection. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ContDiff
namespace Orient.Thin
variable {η β μ M : ℝ} {w : Window} {p : Period} {k : ℕ}

def rate (w : Window) (p : Period) (β C : ℝ) (x y : Plane) :=
  β * C * envelope w.n p (x-y) * Real.exp (fullSum w.m w.n p (x-y))

def fee (w : Window) (p : Period) (β C D : ℝ) (x y : Plane) :=
  rate w p β C x y + D * envelope w.n p (x-y)

def GradCosts (w : Window) (η C D : ℝ) : Prop :=
  0 < C ∧ 0 < D ∧
  (∀ {p : Period}, 4 < p.L → ∀ {β : ℝ}, 0 < β → ∀ x y, y ∈ p.domain →
    p.fold x ≠ y → ∀ u : Plane, ‖u‖ ≤ 1 →
    |deriv (fun t : ℝ => pair w.m w.n β p (x+t • u-y)) 0| ≤
      rate w p β C x y * pair w.m w.n β p (x-y)) ∧
  ∀ {p : Period}, 4 < p.L → ∀ {k : ℕ} (x : Fin k → Plane)
    (i : Fin k) {u : Plane}, ‖u‖ ≤ 1 → ∀ A y,
      |deriv (fun t => keep η p A y (move x i u t)) 0| ≤ D * envelope w.n p (x i-y)

lemma gradCosts (w : Window) (hη : 0 < η) (hs : η ≤ 1/4) :
    ∃ C D : ℝ, GradCosts w η C D := by
  obtain ⟨C,hC,h⟩ := one_pair_gradient w
  obtain ⟨D,hD,h'⟩ := keep_derivative w hη hs
  exact ⟨C,D,hC,hD,h,h'⟩

def labels (p : Period) (x : Fin k → Plane) := Finset.univ.image (p.fold ∘ x)

lemma labels_dom (p : Period) (x : Fin k → Plane) : OnTorus p (labels p x) := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  exact p.fold_mem _

lemma label_mem (p : Period) (x : Fin k → Plane) (i) : p.fold (x i) ∈ labels p x :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

variable {C D : ℝ} {x : Fin k → Plane} {Y : Sites}
namespace GradCosts
variable (hc : GradCosts w η C D)
include hc

lemma rate_nonneg (hb : 0 < β) (p : Period) (x y : Plane) : 0 ≤ rate w p β C x y :=
  mul_nonneg (mul_nonneg (mul_nonneg hb.le hc.1.le) (envelope_nonneg _ _ _)) (Real.exp_pos _).le

lemma factors_move (hp : 4 < p.L) (hb : 0 < β) (i : Fin k) {u : Plane} (hu : ‖u‖ ≤ 1)
    (hY : Admissible p (labels p x) Y) :
    let f := fun t => factors w.m w.n β p Finset.univ (conf Y) (move x i u t)
    DifferentiableAt ℝ f 0 ∧
      |deriv f 0| ≤ (∑ y ∈ Y, rate w p β C (x i) y) * f 0 := by
  intro f
  let g := fun y (t : ℝ) => pair w.m w.n β p (x i + t • u-y)
  let B := ∏ j ∈ Finset.univ.erase i, ∏ y ∈ Y, pair w.m w.n β p (x j-y)
  have hB : 0 ≤ B := Finset.prod_nonneg fun j _ =>
    Finset.prod_nonneg fun y _ => pair_nonneg _ _ _ _ _
  have e : f = fun t => (∏ y ∈ Y, g y t) * B := by
    funext t
    unfold f factors
    rw [sites_conf hY.1,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j hj => ?_)
    · simp only [move,Function.update_self,g]
    · rw [move,Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hg (y) (_ : y ∈ Y) : DifferentiableAt ℝ (g y) 0 :=
    ((pair_smooth hp w.hn w.hm hb).differentiable (by simp) _).comp _
      (show DifferentiableAt ℝ (fun t : ℝ => x i+t • u-y) 0 by fun_prop)
  have hdiff := DifferentiableAt.fun_finsetProd hg
  have h1 (y) (hy : y ∈ Y) : |deriv (g y) 0| ≤ rate w p β C (x i) y * g y 0 := by
    have he : p.fold (x i) ≠ y := fun e => Finset.disjoint_left.mp hY.2
      (label_mem p x i) (e.symm ▸ hy)
    simpa only [g,zero_smul,add_zero] using hc.2.2.1 hp hb (x i) y (hY.1 y hy) he u hu
  rw [e]
  refine ⟨hdiff.mul_const _,?_⟩
  rw [deriv_mul_const hdiff,abs_mul,abs_of_nonneg hB,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (factor_gradient Y g _ hg
    (fun _ _ => pair_nonneg _ _ _ _ _) h1) hB

lemma kernel_move (h : Regime w p β μ η M) (hx : x ∈ sectorSet η p k)
    (i : Fin k) {u : Plane} (hu : ‖u‖ ≤ 1) (hY : Admissible p (labels p x) Y) :
    |deriv (fun t => kernel w β η p Finset.univ (move x i u t) (conf Y)) 0| ≤
      factors w.m w.n β p Finset.univ (conf Y) x *
        ∑ y ∈ Y, fee w p β C D (x i) y * priority η p (labels p x) (Y.erase y) := by
  have hp' : 4*η < p.L := by linarith [h.hp,h.hs]
  have hb : 0 < β := by linarith [h.hb]
  let c := move x i u
  let A : Finset (Fin k) := Finset.univ
  let X := labels p x
  let f := fun t => factors w.m w.n β p A (conf Y) (c t)
  let q := fun t => chanceAt η p A Y (c t)
  have hi := (separated_nearby h.hη hx).self_of_nhds
  have hc' : DifferentiableAt ℝ c 0 := move_diff _ _ _
  have he : c 0 = x := move_zero _ _ _
  have hq : DifferentiableAt ℝ q 0 :=
    ((ordered_smooth h.hη hp' _ A Y).differentiable (by simp) _).comp _ hc'
  have hq0 : q 0 = priority η p X Y := by unfold q; rw [he,chanceAt_eq _ _ hi]; rfl
  have hf0 : 0 ≤ f 0 := factors_nonneg _ _ _ _ _ _ _
  obtain ⟨hf,hf'⟩ := hc.factors_move h.hp hb i hu hY
  have hke : (fun t => kernel w β η p A (c t) (conf Y)) =ᶠ[𝓝 0] fun t => f t * q t := by
    have h1 : c 0 ∈ sectorSet η p k := he.symm ▸ hx
    filter_upwards [hc'.continuousAt.eventually (separated_nearby h.hη h1)] with t ht
    unfold kernel score
    rw [labelled_sites,sites_conf hY.1,Finset.card_image_of_injective _ ht,ordered_eq η p _ _ _ ht]
    rfl
  have hq' : |deriv q 0| ≤ ∑ y ∈ Y, D * envelope w.n p (x i-y) * priority η p X (Y.erase y) := by
    have h1 := chanceAt_deriv h.hη hp' hc' (by rwa [he]) (hc.2.2.2 h.hp x i hu) A Y
    simpa only [marked,he,chanceAt_eq _ _ hi,q,X,labels,A] using h1
  have hpY : 0 ≤ q 0 := hq0.symm ▸ (priority_bounds η p X Y).1
  have h1 : (∑ y ∈ Y, rate w p β C (x i) y) * q 0 ≤
      ∑ y ∈ Y, rate w p β C (x i) y * priority η p X (Y.erase y) := by
    rw [Finset.sum_mul,hq0]
    refine Finset.sum_le_sum fun y hy =>
      mul_le_mul_of_nonneg_left ?_ (hc.rate_nonneg hb p _ _)
    simpa only [Finset.insert_erase hy] using priority_extra η p X (Finset.notMem_erase y Y)
  have he' : factors w.m w.n β p Finset.univ (conf Y) x = f 0 := by unfold f; rw [he]
  change |deriv (fun t => kernel w β η p A (c t) (conf Y)) 0| ≤ _
  rw [hke.deriv_eq,deriv_fun_mul hf hq,he']
  refine (abs_add_le _ _).trans ?_
  change |deriv f 0 * q 0| + |f 0 * deriv q 0| ≤ _
  rw [abs_mul,abs_mul,abs_of_nonneg hpY,abs_of_nonneg hf0]
  calc
    _ ≤ f 0 * (((∑ y ∈ Y, rate w p β C (x i) y) * q 0) + |deriv q 0|) := by
      rw [mul_add,← mul_assoc,mul_comm (f 0) (∑ _y ∈ Y, _)]
      exact add_le_add_left (mul_le_mul_of_nonneg_right hf' hpY) _
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ((add_le_add h1 hq').trans (le_of_eq ?_)) hf0
      simp only [fee,add_mul,Finset.sum_add_distrib,X]

end GradCosts
end Orient.Thin
