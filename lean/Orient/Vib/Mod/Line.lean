import Orient.Vib.Extension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Second variations on affine lines, including the finite sums in (A.6). -/
noncomputable section
open Filter Topology
namespace Orient.Vib.Mod

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev D₂ (f : E → ℝ) := fderiv ℝ (fderiv ℝ f)

structure Line (f : ℝ → ℝ) (d h : ℝ) : Prop where
  near : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ f t
  first : HasDerivAt f d 0
  second : HasDerivAt (deriv f) h 0

namespace Line

variable {f g : ℝ → ℝ} {d h b k : ℝ}

lemma affine (x v : E) (t : ℝ) : HasDerivAt (fun s : ℝ => x+s • v) v t := by
  simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const v).const_add x

lemma along {F : E → ℝ} {x : E} (hF : ContDiffAt ℝ 2 F x) (v : E) :
    Line (fun t : ℝ => F (x+t • v)) (fderiv ℝ F x v) (D₂ F x v v) := by
  have e : x+(0:ℝ) • v = x := by simp
  have n : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun s : ℝ => F (x+s • v))
      (fderiv ℝ F (x+t • v) v) t := by
    have w := (affine x v 0).continuousAt
    rw [ContinuousAt,e] at w
    filter_upwards [w.eventually (hF.eventually (by simp))] with t ht
    exact (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (affine x v t)
  refine ⟨n.mono fun _ a => a.differentiableAt,by simpa only [e] using n.self_of_nhds,?_⟩
  have a := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have p := a.hasFDerivAt.comp_hasDerivAt_of_eq 0 (affine x v 0) e.symm
  have q := p.clm_apply (hasDerivAt_const (0:ℝ) v)
  simp only [map_zero,add_zero] at q
  exact q.congr_of_eventuallyEq (n.mono fun _ ht => ht.deriv)

lemma congr (p : Line f d h) (e : g =ᶠ[𝓝 0] f) : Line g d h :=
  ⟨(p.near.and (eventually_eventually_nhds.mpr e)).mono fun _ h =>
    h.1.congr_of_eventuallyEq h.2, p.first.congr_of_eventuallyEq e,
    p.second.congr_of_eventuallyEq e.deriv⟩

lemma const (c : ℝ) : Line (fun _ => c) 0 0 :=
  ⟨.of_forall fun _ => differentiableAt_const _,hasDerivAt_const _ _,
    by simp; exact hasDerivAt_const _ _⟩

lemma add (p : Line f d h) (q : Line g b k) :
    Line (fun t => f t+g t) (d+b) (h+k) :=
  ⟨(p.near.and q.near).mono fun _ w => w.1.add w.2, p.first.add q.first,
    (p.second.add q.second).congr_of_eventuallyEq
      ((p.near.and q.near).mono fun _ w => (w.1.hasDerivAt.add w.2.hasDerivAt).deriv)⟩

lemma sub (p : Line f d h) (q : Line g b k) :
    Line (fun t => f t-g t) (d-b) (h-k) :=
  ⟨(p.near.and q.near).mono fun _ w => w.1.sub w.2, p.first.sub q.first,
    (p.second.sub q.second).congr_of_eventuallyEq
      ((p.near.and q.near).mono fun _ w => (w.1.hasDerivAt.sub w.2.hasDerivAt).deriv)⟩

lemma mul (p : Line f d h) (q : Line g b k) :
    Line (fun t => f t*g t) (d*g 0+f 0*b) (h*g 0+2*d*b+f 0*k) := by
  refine ⟨(p.near.and q.near).mono fun _ w => w.1.mul w.2,p.first.mul q.first,?_⟩
  have z := (p.second.mul q.first).add (p.first.mul q.second)
  rw [p.first.deriv,q.first.deriv,show h*g 0+d*b+(d*b+f 0*k) = h*g 0 + 2*d*b+f 0*k by ring] at z
  exact z.congr_of_eventuallyEq
    ((p.near.and q.near).mono fun _ w => (w.1.hasDerivAt.mul w.2.hasDerivAt).deriv)

lemma scale (p : Line f d h) (c : ℝ) : Line (fun t => c*f t) (c*d) (c*h) := by
  simpa only [zero_mul,mul_zero,zero_add] using (const c).mul p

lemma sum {ι : Type} {s : Finset ι} {F : ι → ℝ → ℝ} {a b : ι → ℝ}
    (p : ∀ i ∈ s, Line (F i) (a i) (b i)) :
    Line (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (p i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => p j (Finset.mem_insert_of_mem hj))

end Line

lemma bilinear_bound (A : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) :
    |A u v| ≤ ‖A‖*‖u‖*‖v‖ :=
  ((A u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (A.le_opNorm u) (norm_nonneg _))

def quad (A : E →L[ℝ] E →L[ℝ] ℝ) (x : E) := A x x/2

lemma quad_deriv {A : E →L[ℝ] E →L[ℝ] ℝ} (s : ∀ u v, A u v = A v u) (x : E) :
    HasFDerivAt (quad A) (A x) x := by
  have p := (A.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)).const_smul (1/2:ℝ)
  convert! p using 1
  · funext u; simp [quad,div_eq_inv_mul]
  ext u
  simp [ContinuousLinearMap.flip_apply,s u x]
  ring

lemma quad_hess {A : E →L[ℝ] E →L[ℝ] ℝ} (s : ∀ u v, A u v = A v u) :
    D₂ (quad A) = fun _ => A := by
  unfold D₂
  rw [show fderiv ℝ (quad A) = A from funext fun _ => (quad_deriv s _).fderiv]
  exact funext fun _ => A.fderiv

end Orient.Vib.Mod
