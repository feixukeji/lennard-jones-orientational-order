import Orient.Swap.Str.Ends
import Orient.Swap.Strip

/-! Smooth energy in the mixed strip. The commutator at any attenuation
time is bounded by the one at the final time: rationalize the difference
of the two square roots. Thus one row estimate works along both paths. -/
noncomputable section
open Set LJ Orient.Concrete
open scoped Classical
namespace Orient.Swap.Str

def error (d e t : ℝ) :=
  (Real.sqrt d * Real.sqrt (1-t*e) - Real.sqrt e * Real.sqrt (1-t*d))^2/2

lemma error_mono {d e t : ℝ} (hd : d ∈ Icc (0:ℝ) 1) (he : e ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : error d e t ≤ error d e 1 := by
  let a u := Real.sqrt d * Real.sqrt (1-u*e)
  let b u := Real.sqrt e * Real.sqrt (1-u*d)
  have l {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 1-1*x ≤ 1-t*x :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right ht.2 hx.1) _
  have m : a 1 ≤ a t := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (l he)) (by positivity)
  have n : b 1 ≤ b t := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (l hd)) (by positivity)
  have eq (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      |a u-b u| * (a u+b u) = |d-e| := by
    have w {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ 1-u*x :=
      sub_nonneg.mpr ((mul_le_of_le_one_left hx.1 hu.2).trans hx.2)
    have s : 0 ≤ a u+b u := by unfold a b; positivity
    calc
      _ = |(a u-b u)*(a u+b u)| := by rw [abs_mul,abs_of_nonneg s]
      _ = _ := by
        congr 1
        rw [mul_comm,← sq_sub_sq]
        unfold a b
        rw [mul_pow,mul_pow,Real.sq_sqrt hd.1,Real.sq_sqrt he.1,
          Real.sq_sqrt (w he),Real.sq_sqrt (w hd)]
        ring
  have v : |a t-b t| ≤ |a 1-b 1| := by
    have ap : 0 ≤ a t := by unfold a; positivity
    have bp : 0 ≤ b t := by unfold b; positivity
    rcases (add_nonneg ap bp).eq_or_lt with z|p
    · rw [show a t-b t = 0 by linarith,abs_zero]; exact abs_nonneg _
    apply le_of_mul_le_mul_right _ p
    rw [eq t ht,← eq 1 ⟨zero_le_one,le_rfl⟩]
    exact mul_le_mul_of_nonneg_left (add_le_add m n) (abs_nonneg _)
  have z := pow_le_pow_left₀ (abs_nonneg _) v 2
  rw [sq_abs,sq_abs] at z
  exact div_le_div_of_nonneg_right z (by norm_num)

variable {ι : Type} [Fintype ι]

def mult (a : ι → ℝ) (v : ι → Plane) (i : ι) := a i • v i
def atom (v : ι → Plane) (i : ι) : ι → Plane := fun j => if j = i then v i else 0
def block (G : (ι → Plane) → ℝ) (x v : ι → Plane) (i k : ι) :=
  Hess G x (atom v i) (atom v k)

private lemma decompose (a : ι → ℝ) (v : ι → Plane) :
    mult a v = ∑ i, a i • atom v i := by
  funext j
  simp [Finset.sum_apply,mult,atom]

lemma hessian_sum (G : (ι → Plane) → ℝ) (x v : ι → Plane) (a b : ι → ℝ) :
    Hess G x (mult a v) (mult b v) = ∑ i, ∑ k, a i*b k*block G x v i k := by
  rw [decompose,decompose,Hess,map_sum]
  simp only [sum_apply,map_smul,smul_apply,smul_eq_mul,map_sum,Finset.mul_sum,
    block,Hess,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

def lossKernel (s : ι → ℝ) (i k : ι) :=
  error (1-|s i|) (1-|s k|) 1 + max (-s i) 0*max (s k) 0 + max (s i) 0*max (-s k) 0

omit [Fintype ι] in
lemma kernel_sym (s : ι → ℝ) (i k : ι) : lossKernel s i k = lossKernel s k i := by
  unfold lossKernel error
  ring

omit [Fintype ι] in
lemma kernel_nn (s : ι → ℝ) (i k : ι) : 0 ≤ lossKernel s i k := by
  unfold lossKernel error
  positivity

lemma row_estimate (s : ι → ℝ) (v : ι → Plane) (H K : ι → ι → ℝ)
    (r : ι → ℝ) (sym : ∀ i k, K i k = K k i)
    (rows : ∀ i, ∑ k, lossKernel s i k*K i k ≤ r i)
    (nn : ∀ i k, 0 ≤ K i k)
    (off : ∀ i k, i ≠ k → |H i k| ≤ K i k*‖v i‖*‖v k‖) :
    ∑ i, ∑ k, lossKernel s i k * |H i k| ≤ ∑ i, r i*‖v i‖^2 := by
  let f i k := lossKernel s i k*K i k*‖v i‖^2
  have one (i k) : lossKernel s i k*|H i k| ≤ (f i k+f k i)/2 := by
    by_cases e : i = k
    · subst k
      have z : lossKernel s i i = 0 := by
        rcases le_total (s i) 0 with t|t
        · simp [lossKernel,error,max_eq_right t]
        simp [lossKernel,error,max_eq_right (neg_nonpos.mpr t)]
      simp [f,z]
    refine (mul_le_mul_of_nonneg_left (off _ _ e) (kernel_nn _ _ _)).trans ?_
    unfold f
    rw [kernel_sym s k i,sym k i]
    linarith only [mul_nonneg (mul_nonneg (kernel_nn s i k) (nn i k)) (sq_nonneg (‖v i‖-‖v k‖))]
  have a := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun k _ => one i k
  simp only [← Finset.sum_div,Finset.sum_add_distrib] at a
  rw [Finset.sum_comm (f := fun i k => f k i),add_self_div_two] at a
  refine a.trans (Finset.sum_le_sum fun i _ => ?_)
  unfold f
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (rows i) (sq_nonneg _)

variable {G : (ι → Plane) → ℝ} {m v : ι → Plane} {s : ι → ℝ}

def drop (s : ι → ℝ) (i : ι) := 1-|s i|
def pos (s : ι → ℝ) (i : ι) := max (s i) 0
def neg (s : ι → ℝ) (i : ι) := max (-s i) 0

structure SmoothAt (G : (ι → Plane) → ℝ) (s : ι → ℝ) (v : ι → Plane) (B : ℝ)
    (z : ι → Plane) : Prop where
  first : DifferentiableAt ℝ G z
  second : DifferentiableAt ℝ (fderiv ℝ G) z
  symmetric : ∀ i k, block G z v i k = block G z v k i
  convex : ∀ w : ι → Plane, (∀ i, |s i| = 1 → w i = 0) → 0 ≤ Hess G z w w
  budget : (∑ i, ∑ k, lossKernel s i k * |block G z v i k|) ≤ B

variable {B : ℝ}

lemma attenuation_lower {z : ι → Plane} (h : SmoothAt G s v B z)
    (hs : ∀ i, |s i| ≤ 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    -B ≤ Hess G z (v-t • mult (drop s) v) (mult (drop s) v) := by
  let d := drop s
  let a i := 1-t*d i
  have hd (i) : d i ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr (hs i),sub_le_self _ (abs_nonneg _)⟩
  have ha (i) : 0 ≤ a i :=
    sub_nonneg.mpr ((mul_le_of_le_one_left (hd i).1 ht.2).trans (hd i).2)
  have o := h.convex (mult (fun i => Real.sqrt (a i)*Real.sqrt (d i)) v)
    (by intro i e; simp [mult,d,drop,e])
  rw [hessian_sum] at o
  have e : v-t • mult (drop s) v = mult a v := by
    funext i
    simp only [Pi.sub_apply,Pi.smul_apply,mult,a,d,sub_smul,one_smul,mul_smul]
  rw [e,hessian_sum]
  refine le_trans (neg_le_neg (le_trans ?_ h.budget))
    (symmetrize _ _ _ h.symmetric ha (fun i => (hd i).1) o)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have l := error_mono (hd i) (hd k) ht
  have t' : error (d i) (d k) 1 ≤ lossKernel s i k :=
    (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  exact le_trans (le_of_eq (by unfold error a; ring)) (l.trans t')

lemma sign_lower {z : ι → Plane} (h : SmoothAt G s v B z) :
    -B ≤ Hess G z (mult (neg s) v) (mult (pos s) v) := by
  rw [hessian_sum]
  refine (neg_le_neg h.budget).trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k _ => neg_le.mpr ?_
  rw [← mul_neg]
  have l : neg s i*pos s k ≤ lossKernel s i k := by
    unfold neg pos lossKernel error
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  exact (mul_le_mul_of_nonneg_left (neg_le_abs _) (by unfold neg pos; positivity)).trans
    (mul_le_mul_of_nonneg_right l (abs_nonneg _))

theorem smooth_change (hs : ∀ i, |s i| ≤ 1)
    (red : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (-1:ℝ) 1,
      SmoothAt G s v B (m+x • (v-t • mult (drop s) v)))
    (sign : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (-1:ℝ) 1,
      SmoothAt G s v B (m+x • mult (pos s) v+y • mult (neg s) v)) :
    pairSum G m (mult s v) ≤ pairSum G m v + 6*B := by
  have u := attenuate (G := G) (x := m) (v := v) (d := mult (drop s) v)
    (fun t ht x hx => ⟨(red t ht x hx).first,(red t ht x hx).second⟩)
    fun t ht x hx => attenuation_lower (red t (Ioo_subset_Icc_self ht) x (Ioo_subset_Icc_self hx))
      hs (Ioo_subset_Icc_self ht)
  have w := change_sign (G := G) (x := m) (p := mult (pos s) v) (n := mult (neg s) v)
    (fun x hx y hy => ⟨(sign x hx y hy).first,(sign x hx y hy).second⟩)
    fun x hx y hy => sign_lower (sign x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy))
  have add : mult (pos s) v+mult (neg s) v = v-mult (drop s) v := by
    funext i
    simp only [mult,drop,pos,neg,Pi.add_apply,Pi.sub_apply,← add_smul,sub_smul,one_smul,
      sub_sub_cancel]
    rcases le_total 0 (s i) with a|a
    · rw [max_eq_left a,max_eq_right (neg_nonpos.mpr a),abs_of_nonneg a,add_zero]
    rw [max_eq_right a,max_eq_left (neg_nonneg.mpr a),abs_of_nonpos a,zero_add]
  have sub : mult (pos s) v-mult (neg s) v = mult s v := by
    funext i
    simp only [mult,pos,neg,Pi.sub_apply,← sub_smul]
    rcases le_total 0 (s i) with a|a
    · rw [max_eq_left a,max_eq_right (neg_nonpos.mpr a),sub_zero]
    rw [max_eq_right a,max_eq_left (neg_nonneg.mpr a),zero_sub,neg_neg]
  rw [add,sub] at w
  linarith

abbrev Ring (R : ℕ) := supplied R true false

def finiteEnergy (R : ℕ) (G : Patch → ℝ) := G ∘ extendByZero (Ring R)

lemma energy_restrict (R : ℕ) (G : Patch → ℝ) (x : Patch) :
    finiteEnergy R G (restrict (Ring R) x) = (G ∘ common R) x := by
  unfold finiteEnergy common
  simp only [Function.comp_apply]
  congr 1
  ext1 i
  by_cases e : i ∈ Ring R
  · simp [extendByZero,restrict,Run.mask,e,show R ≤ rad i ∧ rad i < 5*R from annulus_mem.mp e]
  simp only [extendByZero,LinearMap.coe_mk,AddHom.coe_mk,Run.mask,dite_eq_right e,
    ite_eq_right (show ¬ (R ≤ rad i ∧ rad i < 5*R) from mt annulus_mem.mpr e)]

def Paths (R k : ℕ) (both : Bool) (G : Patch → ℝ) (x y : Patch) (B : ℝ) :=
  let z := restrict (Ring R)
  let m := (2:ℝ)⁻¹ • (z x+z y)
  let v := (2:ℝ)⁻¹ • (z x-z y)
  let s := fun i : Ring R => sigma (coord R k both i)
  (∀ t ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc (-1:ℝ) 1,
    SmoothAt (finiteEnergy R G) s v B (m+r • (v-t • mult (drop s) v))) ∧
  ∀ t ∈ Icc (-1:ℝ) 1, ∀ r ∈ Icc (-1:ℝ) 1,
    SmoothAt (finiteEnergy R G) s v B (m+t • mult (pos s) v+r • mult (neg s) v)

theorem smooth_cost {r : Run} {j k : ℕ} {p : Period} {ν : Channel}
    {both : Bool} {x y a b : Seam} {G : Patch → ℝ} {C t : ℝ}
    (swap : Crossed r j p ν k both x y a b)
    (h : Paths (r.a.R j) k both G x.field y.field
      ((C*mass₂ (strips (r.a.R j) k both) (x.field-y.field)+t)/6)) :
    change (G ∘ common (r.a.R j)) x y a b ≤
      C*mass₂ (strips (r.a.R j) k both) (x.field-y.field)+t := by
  let R := r.a.R j
  let z := restrict (Ring R)
  let m := (2:ℝ)⁻¹ • (z x.field+z y.field)
  let v := (2:ℝ)⁻¹ • (z x.field-z y.field)
  let s := fun i : Ring R => sigma (coord R k both i)
  have e (i : Ring R) : |s i| ≤ 1 := by
    unfold s sigma
    rw [abs_mul,abs_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (theta_le _)).trans (theta_le _)
  have w := smooth_change e h.1 h.2
  have x' : m+v = z x.field := by unfold m v; module
  have y' : m-v = z y.field := by unfold m v; module
  have a' : m + mult s v = z a.field := by
    rw [swap.field₁]
    funext i
    simp only [m,v,z,s,mult,restrict,exchange,White.blend,scale,Pi.smul_apply,Pi.add_apply,
      Pi.sub_apply,Function.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,R]
    module
  have b' : m - mult s v = z b.field := by
    rw [swap.field₂]
    funext i
    simp only [m,v,z,s,mult,restrict,exchange,White.blend,scale,Pi.smul_apply,Pi.add_apply,
      Pi.sub_apply,Function.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,R]
    module
  unfold pairSum at w
  rw [a',b',x',y'] at w
  erw [energy_restrict R G a.field,energy_restrict R G b.field,
    energy_restrict R G x.field,energy_restrict R G y.field] at w
  unfold change
  unfold R at w
  linarith only [w]

end Orient.Swap.Str
