import SunHu.VibLimit

/-! §2.4 and Proposition 4.3. Transfer C¹,¹ bounds on free energy to
the scalar correction in the spacing equation, including the change
of physical area. -/
open Set Filter Real Topology
noncomputable section
namespace SunHu.Vib

variable {S : Set ℝ} {C l u : ℝ} {f g : ℝ → ℝ}

def Close (S : Set ℝ) (ε : ℝ) (f g : ℝ → ℝ) :=
  ∀ x ∈ S, |f x-g x| ≤ ε ∧ |deriv f x-deriv g x| ≤ ε

theorem Close.trans {h : ℝ → ℝ} {a b : ℝ}
    (f₁ : Close S a f g) (f₂ : Close S b g h) : Close S (a+b) f h := by
  intro x e
  exact ⟨(abs_sub_le _ (g x) _).trans (add_le_add (f₁ x e).1 (f₂ x e).1),
    (abs_sub_le _ (deriv g x) _).trans (add_le_add (f₁ x e).2 (f₂ x e).2)⟩

theorem Close.plus {F G : ℝ → ℝ} {a b : ℝ}
    (h : Close S a f g) (k : Close S b F G)
    (d₁ : ∀ x ∈ S, DifferentiableAt ℝ f x) (d₂ : ∀ x ∈ S, DifferentiableAt ℝ g x)
    (d₃ : ∀ x ∈ S, DifferentiableAt ℝ F x) (d₄ : ∀ x ∈ S, DifferentiableAt ℝ G x) :
    Close S (a+b) (f+F) (g+G) := by
  intro x e
  rw [deriv_add (d₁ x e) (d₃ x e),deriv_add (d₂ x e) (d₄ x e),
    Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_sub_add_comm (deriv f x)]
  exact ⟨(abs_add_le _ _).trans (add_le_add (h x e).1 (k x e).1),
    (abs_add_le _ _).trans (add_le_add (h x e).2 (k x e).2)⟩

/-- A function error bounded by ε = h² yields a C¹ error O(h),
using a single difference quotient in the spacing variable. -/
theorem Close.of_value {T : Set ℝ} {h : ℝ} (hp : 0 < h) (le : h ≤ 1)
    (r : Regular S C f) (s : Regular S C g)
    (room : ∀ x ∈ T, Icc x (x+h) ⊆ S)
    (small : ∀ x ∈ S, |f x-g x| ≤ h^2) :
    Close T ((2*C+2)*h) f g := by
  intro x e
  have a := room x e (left_mem_Icc.mpr (by linarith))
  have b := r.compare s hp (room x e) small
  rw [show 2*h^2/h = 2*h by field_simp] at b
  exact ⟨(small _ a).trans (by nlinarith [r.nonneg]), by linarith⟩

variable (p : Powers)
theorem ell_le {t : ℝ} (h : 1 ≤ t) : p.ell t ≤ p.a :=
  mul_le_of_le_one_right p.a_pos.le
    (Real.rpow_le_one_of_one_le_of_nonpos h (neg_nonpos.mpr (inv_pos.mpr p.n_pos).le))

def budget (C : ℝ) := (1+p.a/2)*C + ((3+p.a)/2*C)*(p.a*p.n⁻¹)

theorem Regular.correction (r : Regular S C f) (conv : Convex ℝ S) (hl : 1 ≤ l)
    (covered : ∀ t ∈ Icc l u, p.ell t ∈ S) :
    p.RegularCorrection l u (budget p C) f := by
  have a := p.a_pos
  have n := p.n_pos
  have c := r.nonneg
  have e (x) (hx : x ∈ Icc l u) : 1 ≤ x := hl.trans hx.1
  have b (x) (hx : x ∈ Icc l u) : |p.ell x| ≤ p.a := by
    rw [abs_of_pos (p.ell_pos (one_pos.trans_le (e x hx)))]
    exact ell_le p (e x hx)
  have lip (x) (hx : x ∈ Icc l u) (y) (hy : y ∈ Icc l u) :
      |p.correction f x - p.correction f y| ≤ budget p C * |x-y| := by
    let X := p.ell x
    let Y := p.ell y
    have u₁ : |X*(deriv f X - deriv f Y)| ≤ p.a*(C*|X-Y|) := by
      rw [abs_mul]
      exact mul_le_mul (b x hx) (r.lip X (covered _ hx) Y (covered _ hy)) (abs_nonneg _) a.le
    have u₂ : |(X-Y)*deriv f Y| ≤ |X-Y| *C := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (r.slope Y (covered _ hy)) (abs_nonneg _)
    have u₃ := r.lip_value conv (covered x hx) (covered y hy)
    have v := mul_le_mul_of_nonneg_left (p.ell_lip (e x hx) (e y hy))
      (show 0 ≤ (3+p.a)/2*C by positivity)
    have z : 0 ≤ (1+p.a/2)*C*|x-y| := by positivity
    unfold Powers.correction budget
    unfold X Y at u₁ u₂
    rw [abs_le]
    constructor <;> linarith [abs_le.mp u₁,abs_le.mp u₂,abs_le.mp u₃]
  refine ⟨?_,?_,lip⟩
  · apply LipschitzOnWith.continuousOn (K:=⟨budget p C,by unfold budget; positivity⟩)
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq]
    exact lip x hx y hy
  · intro x hx
    have f₁ := r.value _ (covered x hx)
    have f₂ := mul_le_mul (b x hx) (r.slope _ (covered x hx)) (abs_nonneg _) a.le
    rw [←abs_mul] at f₂
    unfold Powers.correction budget
    rw [abs_le]
    have j : 0 ≤ ((3+p.a)/2*C)*(p.a*p.n⁻¹) := by positivity
    constructor <;> linarith [abs_le.mp f₁,abs_le.mp f₂]

theorem Close.correction {x : ℝ} (d : Close S C f g)
    (hx : 1 ≤ x) (e : p.ell x ∈ S) :
    |p.correction f x-p.correction g x| ≤ (1+p.a/2)*C := by
  obtain ⟨u,v⟩ := d _ e
  have a := ell_le p hx
  have b := p.ell_pos (one_pos.trans_le hx)
  have t := mul_le_mul a v (abs_nonneg _) p.a_pos.le
  rw [←abs_of_pos b,←abs_mul,abs_of_pos b] at t
  unfold Powers.correction
  rw [abs_le]
  constructor <;> linarith [abs_le.mp u,abs_le.mp t]

theorem roots {lo hi : ℝ} (gap : p.e < lo) (le : lo ≤ hi) (C : ℝ) :
    ∃ l u, 1 < l ∧ l ≤ u ∧
    ∀ᶠ β : ℝ in atTop, ∀ μ ∈ Icc lo hi, ∀ S : Set ℝ, Convex ℝ S →
      (∀ t ∈ Icc l u, p.ell t ∈ S) → ∀ f, Regular S C f →
        ∃! t, t ∈ Icc l u ∧ p.balance β μ f t = 0 := by
  obtain ⟨l,u,hl,hu,d⟩ := p.interval_roots gap le (budget p C)
  exact ⟨l,u,hl,hu,d.mono fun _ j m h _ cv covered f r =>
    j m h f (r.correction p cv hl.le covered)⟩

/-- The finite C¹ comparison controls the entire spacing through
the area-corrected equation. -/
theorem spacing_change {β μ x y ε : ℝ} (r : Regular S C f) (conv : Convex ℝ S)
    (hl : 1 < l) (covered : ∀ t ∈ Icc l u, p.ell t ∈ S) (d : Close S ε f g)
    (hp : 0 < β) (big : budget p C < β*p.modulus l)
    (hx : x ∈ Icc l u) (hy : y ∈ Icc l u)
    (e : p.balance β μ f x = 0) (h : p.balance β μ g y = 0) :
    |p.ell x - p.ell y| ≤
      p.a*p.n⁻¹*((1+p.a/2)*ε/(β*p.modulus l-budget p C)) := by
  have a := p.root_distance hl hp hx hy (r.correction p conv hl.le covered) e h
  have b := d.correction p (hl.le.trans hy.1) (covered _ hy)
  have k := p.a_pos
  have m := p.n_pos
  apply (p.ell_lip (hl.le.trans hx.1) (hl.le.trans hy.1)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ (sub_pos.mpr big),mul_comm]
  exact a.trans b

end SunHu.Vib

