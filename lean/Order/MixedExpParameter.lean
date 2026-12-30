import Orient.Thin.Mixed
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Differentiate a mixed operation in one auxiliary parameter. The
spatial directions and the parameter direction are constant in the
product space, so only symmetry of the second differential is needed. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.MixedExp
open Thin

variable {k : ℕ} {s : Set (Args k)} {x : Args k}

private lemma spatial {F : ℝ × Args k → ℝ} {t : ℝ}
    (h : DifferentiableAt ℝ F (t,x)) (v : Args k) :
    deriv (fun r : ℝ => F (t,x+r • v)) 0 = fderiv ℝ F (t,x) (0,v) := by
  have path : HasDerivAt (fun r : ℝ => (t,x+r • v)) (0,v) 0 := by
    refine (hasDerivAt_const _ _).prodMk ?_
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h' : DifferentiableAt ℝ F (t,x+(0:ℝ) • v) := by simpa
  simpa only [Function.comp_def,zero_smul,add_zero] using
    (h'.hasFDerivAt.comp_hasDerivAt 0 path).deriv

private lemma eval_path {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {a b : E} {c : ℝ → E} {t : ℝ}
    (df : DifferentiableAt ℝ (fderiv ℝ F) a) (dc : HasDerivAt c b t)
    (ha : a = c t) (v : E) :
    HasDerivAt (fun r => fderiv ℝ F (c r) v) (fderiv ℝ (fderiv ℝ F) a b v) t := by
  have h := df.hasFDerivAt.comp_hasDerivAt_of_eq t dc ha
  simpa only [map_zero,add_zero] using! h.clm_apply (hasDerivAt_const t v)

private lemma swap {F : ℝ × Args k → ℝ} {D : Args k → ℝ} {t : ℝ}
    (sm : ContDiffAt ℝ 2 F (t,x))
    (h : ∀ᶠ y in 𝓝 x, HasDerivAt (fun u => F (u,y)) (D y) t) (v : Args k) :
    HasDerivAt (fun u => deriv (fun r : ℝ => F (u,x+r • v)) 0)
      (deriv (fun r : ℝ => D (x+r • v)) 0) t := by
  let e : ℝ × Args k := (1,0)
  let w : ℝ × Args k := (0,v)
  have dt (y : Args k) : HasDerivAt (fun u : ℝ => (u,y)) e t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  have dx : HasDerivAt (fun r : ℝ => (t,x+r • v)) w 0 := by
    refine (hasDerivAt_const _ _).prodMk ?_
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have df := (sm.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have smooth := sm.eventually (by norm_num)
  have eq : (fun u => deriv (fun r : ℝ => F (u,x+r • v)) 0) =ᶠ[𝓝 t]
      fun u => fderiv ℝ F (u,x) w := by
    filter_upwards [(dt x).continuousAt.tendsto.eventually smooth] with u hu
    exact spatial (hu.differentiableAt (by norm_num)) _
  have b : (fun r : ℝ => D (x+r • v)) =ᶠ[𝓝 0]
      fun r => fderiv ℝ F (t,x+r • v) e := by
    have path : Tendsto (fun r : ℝ => (t,x+r • v)) (𝓝 0) (𝓝 (t,x)) := by
      simpa using dx.continuousAt.tendsto
    have path' : Tendsto (fun r : ℝ => x+r • v) (𝓝 0) (𝓝 x) :=
      (continuous_snd.tendsto (t,x)).comp path
    filter_upwards [path'.eventually h,path.eventually smooth] with r hr hs
    exact hr.unique ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (dt _))
  have ex : deriv (fun r : ℝ => D (x+r • v)) 0 = fderiv ℝ (fderiv ℝ F) (t,x) w e := by
    exact b.deriv_eq.trans (eval_path df dx (by simp) e).deriv
  rw [ex,sm.isSymmSndFDerivAt (by simp) w e]
  exact (eval_path df (dt x) rfl w).congr_of_eventuallyEq eq

def Joint (n : ℕ) (s : Set (Args k)) (F : ℝ → SectorFn k) :=
  ∀ A, ContDiffOn ℝ n (fun z : ℝ × Args k => F z.1 z.2 A) (univ ×ˢ s)

variable {F G : ℝ → SectorFn k}

lemma joint_mixed (hs : IsOpen s) (sm : Joint 7 s F)
    (l : List (Op k)) {m : ℕ} (hl : m+l.length ≤ 7) :
    Joint m s (fun t => mixed l (F t)) := by
  induction l generalizing m with
  | nil =>
    intro A
    exact (sm A).of_le (by exact_mod_cast (show m ≤ 7 by simpa using hl))
  | cons o l ih =>
    rw [List.length_cons] at hl
    intro A
    rcases o with ⟨i,_|d⟩
    · have step := ih (m := m) (by omega)
      exact (step A).sub (step (A.erase i))
    have step := ih (m := m+1) (by omega) A
    have op : IsOpen ((univ : Set ℝ) ×ˢ s) := isOpen_univ.prod hs
    have df : ContDiffOn ℝ m (fderiv ℝ (fun z : ℝ × Args k => mixed l (F z.1) z.2 A))
        (univ ×ˢ s) := step.fderiv_of_isOpen op (by simp)
    refine (df.clm_apply (contDiffOn_const (c := ((0:ℝ),dir i d)))).congr ?_
    rintro ⟨t,y⟩ hy
    dsimp only
    rw [mixed_dir]
    exact spatial ((step.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)) _

theorem parameter (hs : IsOpen s) (sm : Joint 7 s F)
    (der : ∀ t y, y ∈ s → ∀ A, HasDerivAt (fun u => F u y A) (G t y A) t)
    (l : List (Op k)) (hl : l.length ≤ 6) (hx : x ∈ s) (A) (t : ℝ) :
    HasDerivAt (fun u => mixed l (F u) x A) (mixed l (G t) x A) t := by
  induction l generalizing x A with
  | nil => exact der _ _ hx _
  | cons o l ih =>
    rw [List.length_cons] at hl
    rcases o with ⟨i,_|d⟩
    · exact (ih (by omega) hx A).sub (ih (by omega) hx (A.erase i))
    simp only [mixed_dir]
    have h := joint_mixed hs sm l (m := 2) (by omega) A
    have op : IsOpen ((univ : Set ℝ) ×ˢ s) := isOpen_univ.prod hs
    exact swap (F := fun z => mixed l (F z.1) z.2 A) (D := fun y => mixed l (G t) y A)
      (h.contDiffAt (op.mem_nhds (show (t,x) ∈ univ ×ˢ s from ⟨mem_univ _,hx⟩)))
      ((hs.eventually_mem hx).mono fun _ hy => ih (by omega) hy A) _

end Orient.Evo.MixedExp
