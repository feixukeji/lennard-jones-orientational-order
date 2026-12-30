import Orient.Vib.Mod.Periodic
import Orient.Vib.Fin.Homogeneous

/-! Translation symmetries imply a zero first variation at the origin.
This also deals with the linear terms of every finite correction list. -/
noncomputable section
open LJ Finset Filter Topology Orient.Concrete Orient.Vib.FinVol
namespace Orient.Vib.Mod

variable {M : ℕ} {a : Params} {U : Correction} {l L : ℝ}

lemma smooth_move (h : 0 < M) (a : Params) (U : Correction) (l : ℝ)
    (v : Lattice) (u : Field M) :
    smoothEnergy a U l (move h v u) = smoothEnergy a U l u := by
  unfold smoothEnergy
  simp only [shifted,show ∀ i, move h v u i = u (translation h v i) from fun _ => rfl]
  exact Fintype.sum_equiv (translation h v) _ _ (fun _ => rfl)

def atom (i : Sites M) (v : Plane) : Field M := fun j => if j = i then v else 0

lemma sum_atom (u : Field M) : ∑ i, atom i (u i) = u := by
  ext1 j
  simp [Finset.sum_apply,atom]

theorem stationary_origin (m : Margin a l) (reg : Regular a.η L U) (M : ℕ) :
    fderiv ℝ (smoothEnergy a U l (M := M)) 0 = 0 := by
  let F := smoothEnergy a U l (M := M)
  let D := fderiv ℝ F 0
  have d (v : Field M) : D v = deriv (fun t : ℝ => F (t • v)) 0 := by
    have p : ContDiffAt ℝ 2 F 0 := ((smooth_energy m reg M).of_le (by norm_num)).contDiffAt
    simpa only [zero_add] using (Line.along p v).first.deriv.symm
  have e (i j : Sites M) (v : Plane) : D (atom i v) = D (atom j v) := by
    have hm := (Nat.zero_le _).trans_lt i.1.isLt
    obtain ⟨p,hp⟩ := transitive hm i j
    have q (t : ℝ) : move hm p (t • atom j v) = t • atom i v := by
      ext1 k
      simp only [move,Function.comp_apply,Pi.smul_apply,atom,← hp,Equiv.apply_eq_iff_eq]
    rw [d,d]
    exact congrArg (fun f : ℝ → ℝ => deriv f 0) (funext fun t =>
      by rw [← q]; exact smooth_move hm a U l _ _)
  have z (i : Sites M) (v : Plane) : D (atom i v) = 0 := by
    have eq : D (fun _ => v) = 0 := by
      rw [d]
      have p : (fun t : ℝ => F (t • fun _ => v)) = fun _ => F 0 := by
        funext t
        rw [show t • (fun _ : Sites M => v) = shift 0 (t • v) by ext1; simp [shift]]
        exact smooth_shift _ _ _ _ _
      rw [p,deriv_const]
    rw [← sum_atom (fun _ : Sites M => v),map_sum] at eq
    simp_rw [fun j => e j i v] at eq
    have h : 0 < M := (Nat.zero_le _).trans_lt i.1.isLt
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul] at eq
    exact (mul_eq_zero.mp eq).resolve_left (by positivity)
  apply ContinuousLinearMap.ext
  intro u
  change D u = 0
  rw [← sum_atom u,map_sum]
  exact sum_eq_zero fun i _ => z i _

lemma support_lower {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (s : ContDiff ℝ 2 f) (x v : E) {B : ℝ}
    (h : ∀ y, B ≤ D₂ f y v v) :
    f x + fderiv ℝ f x v + B/2 ≤ f (x+v) := by
  let X := fun t : ℝ => x + t • v
  let F := fun t : ℝ => f (X t) - B/2*t^2
  let D := fun t : ℝ => fderiv ℝ f (X t) v - B*t
  have d (t) : HasDerivAt F (D t) t := by
    have a := (s.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (Line.affine x v t)
    convert! a.sub (((hasDerivAt_id' t).pow 2).const_mul (B/2)) using 1
    norm_num [D,X]
    ring
  have p (t) : HasDerivAt D (D₂ f (X t) v v - B) t := by
    have a := ((s.fderiv_right (m := 1) (by norm_num)).differentiable_one
      (X t)).hasFDerivAt.comp_hasDerivAt t (Line.affine x v t)
    simpa only [map_zero,add_zero,mul_one] using!
      (a.clm_apply (hasDerivAt_const t v)).sub ((hasDerivAt_id' t).const_mul B)
  have w := monotone_of_deriv_nonneg (fun t => (p t).differentiableAt)
    (fun t => by rw [(p t).deriv]; exact sub_nonneg.mpr (h _))
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F D zero_lt_one
    (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => d t)
  have y := w ht.1.le
  rw [he] at y
  simp [F,D,X] at y
  linarith

structure Forms (a : Params) (U : Correction) (l c C : ℝ) (M : ℕ) : Prop where
  lo : 0 < c
  hi : 0 < C
  bound : ∀ u v : Field M, D₂ (smoothEnergy a U l) u v v ∈ Set.Icc (c*edges v) (C*edges v)

variable {c C : ℝ}

theorem Forms.nonneg (h : Forms a U l c C M) (m : Margin a l) (reg : Regular a.η L U)
    (u : Field M) : 0 ≤ smoothEnergy a U l u := by
  have p := support_lower ((smooth_energy m reg M).of_le (m := 2) (by norm_num)) 0 u
    (B := 0) (fun y => (mul_nonneg h.lo.le (edges_nn u)).trans (h.bound y u).1)
  simpa only [energy_origin m,stationary_origin m reg,zero_apply,
    zero_div,zero_add] using p

lemma Forms.regular_eq (h : Forms a U l c C M) (m : Margin a l) (reg : Regular a.η L U)
    (top n : ℕ) (u : Field M) :
    regularBase a U top l n u = Real.exp (-continued a U top l n u) := by
  rw [regularBase,ENNReal.toReal_ofReal (h.nonneg m reg u)]
  rfl

end Orient.Vib.Mod
