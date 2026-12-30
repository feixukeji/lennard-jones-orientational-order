import SunHu.StaticUpper
import SunHu.Assembly

/-! Cancellation of the order log β entropy term. Use the supports
at μ and μ - 2 log β / β, always charging strain at the original μ. -/
open LJ LJ.Low LJ.LowStatement MeasureTheory Filter Topology Real Set
noncomputable section
namespace SunHu.Thermal

variable {p : Powers} {μ lo hi a s t M β : ℝ}

theorem ref_mono (p : Powers) (e : p.e < lo) (h : lo ≤ hi) :
    p.reference lo ≤ p.reference hi := by
  obtain ⟨v,u⟩ := p.reference_spec e
  obtain ⟨w,f⟩ := p.reference_spec (e.trans_le h)
  exact (p.chem_strict.le_iff_le v.le w.le).mp (by rw [u,f]; exact h)

theorem rho_mono (p : Powers) (s₀ : 0 < s) (w : s ≤ t) : rho p s ≤ rho p t := by
  have t₀ := s₀.trans_le w
  apply inv_anti₀ (by have := p.ell_pos t₀; positivity : 0 < √3/2*p.ell t^2)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (p.ell_pos t₀).le
    (mul_le_mul_of_nonneg_left (stretch_le p s₀ w) p.a_pos.le) 2

theorem rho_diff (p : Powers) (h : 1 ≤ s) (w : s ≤ t) :
    rho p t-rho p s ≤ rho p s*(t-s) := by
  have v := zero_lt_one.trans_le h
  have u := v.trans_le w
  have e : (stretch p s/stretch p t)^2 = (t/s) ^ (2/p.n) := by
    rw [stretch,stretch,←div_rpow v.le u.le,←rpow_mul_natCast (div_nonneg v.le u.le),
      show -p.n⁻¹*((2:ℕ):ℝ) = -(2/p.n) by push_cast; ring,rpow_neg (by positivity),
      ← inv_rpow (by positivity),inv_div]
  have b : (stretch p s/stretch p t)^2 ≤ t/s := by
    rw [e]
    exact rpow_le_self_of_one_le ((one_le_div v).mpr w) ((div_le_one p.n_pos).mpr p.n_gt.le)
  have r := rho_scale p u v
  have c : t/s ≤ 1+(t-s) := (div_le_iff₀ v).mpr (by nlinarith)
  linarith [mul_le_mul_of_nonneg_left (b.trans c) (rho_pos p v).le]

def speed (p : Powers) (a : ℝ) := p.n/2*p.slope a
theorem speed_pos (p : Powers) (b : 1 < a) : 0 < speed p a :=
  mul_pos (half_pos p.n_pos) ((p.slope_nonneg le_rfl).trans_lt
    (p.slope_strict (show (1:ℝ) ∈ Ici 1 by simp) b.le b))

theorem chem_diff (p : Powers) (b : 1 < a) (g : a ≤ s) (w : s ≤ t) :
    speed p a*(t-s) ≤ p.chem t-p.chem s := by
  have h := b.le.trans g
  have j := h.trans w
  have k := p.slope_strict.monotoneOn
  have o := p.n_pos
  unfold Powers.chem Powers.g speed
  linarith [p.lat_mono h j w,mul_le_mul_of_nonneg_left (k b.le h g)
    (mul_nonneg o.le (sub_nonneg.mpr w)),mul_le_mul_of_nonneg_left (k h j w)
    (mul_nonneg o.le (zero_lt_one.trans_le j).le)]

def balance (p : Powers) (β t s : ℝ) := β/2*(H p t+H p s)

theorem balance_le (b : 1 < a) (g : a ≤ s) (w : s ≤ t) (h : t ≤ M) (bt : 1 ≤ β)
    (f : p.chem t = μ) (z : p.chem s = μ-2*log β/β) {C : ℝ} (c : 0 ≤ C)
    (l : ∀ v ∈ Icc a M, ∀ μ : ℝ,
      rho p v*(β*(μ-p.lat v)-log β-C) ≤ β*pressure p.m p.n β μ) :
    balance p β t s ≤ β*pressure p.m p.n β μ + rho p M*(C+4/speed p a) := by
  have bp := zero_lt_one.trans_le bt
  have sp₀ := (zero_lt_one.trans b).trans_le g
  have q := rho_mono p sp₀ w
  have u := rho_mono p (sp₀.trans_le w) h
  have hp := speed_pos p b
  have d := chem_diff p b g w
  rw [f,z] at d
  have e : (t-s)*(log β) ≤ 8/speed p a := by
    apply (le_div_iff₀ hp).mpr
    have k := Constants.log_square bt
    rw [div_pow,div_le_div_iff₀ (sq_pos_of_pos bp) bp] at k
    have j : (log β)^2 ≤ 4*β := le_of_mul_le_mul_right (by linarith) bp
    have o := mul_le_mul_of_nonneg_right d (log_nonneg bt)
    field_simp at o
    apply le_of_mul_le_mul_right _ bp
    linarith
  have r : (rho p t-rho p s)*log β ≤ rho p M*(8/speed p a) := by
    have y := mul_le_mul_of_nonneg_right (rho_diff p (b.le.trans g) w) (log_nonneg bt)
    rw [mul_assoc] at y
    exact y.trans (mul_le_mul (q.trans u) e (mul_nonneg (sub_nonneg.mpr w) (log_nonneg bt))
      (rho_pos p ((sp₀.trans_le w).trans_le h)).le)
  have j : β*(μ-p.lat s) = β*p.g s+2*log β := by
    unfold Powers.chem at z
    field_simp at z
    linarith
  have i : β*(μ-p.lat t) = β*p.g t := by unfold Powers.chem at f;rw [←f];ring
  have y := l s ⟨g,w.trans h⟩ μ
  have v := l t ⟨g.trans w,h⟩ μ
  rw [j] at y
  rw [i] at v
  unfold balance H
  rw [show 8/speed p a = 2*(4/speed p a) by ring] at r
  linarith [mul_le_mul_of_nonneg_right (q.trans u) c,mul_le_mul_of_nonneg_right u c]


/-- The comparison with a ground reference gas uses the actual chemical
potential in the energy and the original compression for all errors. -/
structure Estimate (p : Powers) (β μ C : ℝ) where
  Z : ℝ
  free : Z ≤ β*pressure p.m p.n β μ + C
  upper : ∀ᶠ L : ℝ in atTop, Local.poissonInt (Local.square 0 L) (weight p β (p.reference μ)) ≤
    ENNReal.ofReal (exp (C*L^2-L^2))
  energy : ∀ᶠ L : ℝ in atTop, ∀ (k : ℕ) (x : Fin k → Plane),
    Function.Injective x → (∀ i, x i ∈ squareBox L) →
      -β*(Gen.energy p.m p.n x - μ*k) + β/8 * U p (p.reference μ) x ≤
        (Z+1)*L^2 + (log β*k-β/8*U p (p.reference μ) x)

theorem comparison (A : Pairs p) (bt : 0 < β) (f : p.chem t = μ) (w : 1 < t)
    (z : p.chem s = μ-2*log β/β) (g : 1 < s) :
    ∀ᶠ L : ℝ in atTop, ∀ (k : ℕ) (x : Fin k → Plane),
    Function.Injective x → (∀ i, x i ∈ squareBox L) →
      -β*(Gen.energy p.m p.n x - μ*k) + β/8 * U p t x ≤
        (balance p β t s+1)*L^2 + (log β*k-β/8*U p t x) := by
  have e : 0 < 1/β := by positivity
  filter_upwards [reserve A w e,reserve A g e] with L i j k x hx m
  have k₁ := mul_le_mul_of_nonneg_left (i k x hx m) bt.le
  have k₂ := mul_le_mul_of_nonneg_left ((div_nonneg (U_nn A (zero_lt_one.trans g) hx) zero_le_two).trans
    (j k x hx m)) bt.le
  rw [f] at k₁
  rw [z] at k₂
  unfold balance
  field_simp at k₁ k₂
  linarith

theorem estimates (A : Pairs p) (e : p.e < lo) (b : lo ≤ hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop, ∀ μ ∈ Icc lo hi, Nonempty (Estimate p β μ C) := by
  let v := (p.e+lo)/2
  have y : p.e < v := by unfold v; linarith
  have l : v < lo := by unfold v; linarith
  let a := p.reference v
  let M := p.reference hi
  have h : 1 < a := (p.reference_spec y).1
  have f : a ≤ M := ref_mono p y (l.le.trans b)
  obtain ⟨K,k,lw⟩ := lower A h f
  obtain ⟨J,j,up⟩ := upper A (h.le.trans f)
  let C := max J (rho p M*(K+4/speed p a))
  have u : Tendsto (fun β : ℝ => 2*log β/β) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (isLittleO_log_rpow_atTop (r:=(1:ℝ)) one_pos).tendsto_div_nhds_zero.const_mul (2:ℝ)
  refine ⟨C,j.trans_le (le_max_left _ _),?_⟩
  filter_upwards [lw,up,eventually_ge_atTop 1,u.eventually (gt_mem_nhds (sub_pos.mpr l))]
    with β a₀ a₁ bt hs μ m
  have bp := zero_lt_one.trans_le bt
  let w := μ-2*log β/β
  have i : v ≤ w := by unfold w; linarith [m.1]
  have r : w ≤ μ := sub_le_self _ (div_nonneg (mul_nonneg zero_le_two (log_nonneg bt)) bp.le)
  have z := p.reference_spec (y.trans_le i)
  have t := p.reference_spec (e.trans_le m.1)
  have w₁ := ref_mono p y i
  have w₂ := ref_mono p (y.trans_le i) r
  have w₃ := ref_mono p (e.trans_le m.1) m.2
  refine ⟨⟨_,(balance_le h w₁ w₂ w₃ bt t.2 z.2 k a₀).trans
    (add_le_add_right (le_max_right J _) _),?_,comparison A bp t.2 t.1 z.2 z.1⟩⟩
  filter_upwards [a₁ _ ⟨t.1.le,w₃⟩] with L a₂
  exact a₂.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
    (sub_le_sub_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) _)))

end SunHu.Thermal
