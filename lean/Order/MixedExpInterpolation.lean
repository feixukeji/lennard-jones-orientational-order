import Order.MixedExpProduct
import Order.MixedExpParameter

/-! For a deletion, take the mean value after applying the outer word.
Its single interpolation parameter works for the entire product rule. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.MixedExp
open Thin

variable {k : ℕ} {s : Set (Args k)} {u : SectorFn k} {x : Args k}
  {q : List (Op k)} {E : ℝ}

def expo (u : SectorFn k) : SectorFn k := fun y B => Real.exp (u y B)

lemma expo_smooth (sm : SmoothOn 7 s u) : SmoothOn 7 s (expo u) := fun B => (sm B).exp

private def blend (u : SectorFn k) (i : Fin k) (t : ℝ) : SectorFn k :=
  fun y B => t * u y B + (1-t) * u y (B.erase i)

private lemma blend_smooth (sm : SmoothOn 7 s u) (i : Fin k) (t : ℝ) :
    SmoothOn 7 s (blend u i t) :=
  fun B => (contDiffOn_const.mul (sm B)).add (contDiffOn_const.mul (sm (B.erase i)))

private lemma blend_exp (h : ∀ B, Real.exp (u x B) ≤ E) (i : Fin k)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (B) : Real.exp (blend u i t x B) ≤ E := by
  let M := max (u x B) (u x (B.erase i))
  have b : blend u i t x B ≤ M := by
    refine (add_le_add (mul_le_mul_of_nonneg_left (show u x B ≤ M from le_max_left _ _) ht.1)
      (mul_le_mul_of_nonneg_left (show u x (B.erase i) ≤ M from le_max_right _ _)
        (sub_nonneg.mpr ht.2))).trans_eq ?_
    ring
  refine (Real.exp_le_exp.mpr b).trans ?_
  unfold M
  rcases le_total (u x B) (u x (B.erase i)) with e|e
  · rw [max_eq_right e]; exact h _
  rw [max_eq_left e]; exact h _

private lemma blend_bound (hs : IsOpen s) (hx : x ∈ s) (sm : SmoothOn 7 s u)
    (i : Fin k) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (a : List (Op k)) (ha : a.length ≤ 7) {R : ℝ}
    (b : ∀ B, |mixed a u x B| ≤ R) (B) :
    |mixed a (blend u i t) x B| ≤ R := by
  let v : SectorFn k := fun y A => u y (A.erase i)
  have f : SmoothOn 7 s (fun y A => t * u y A) := fun A => contDiffOn_const.mul (sm A)
  have g : SmoothOn 7 s (fun y A => (1-t) * v y A) := fun A => contDiffOn_const.mul (sm _)
  unfold blend
  rw [add hs f g a ha hx B,scale,scale]
  unfold v
  rw [mixed_erase]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left (b _) ht.1)
    (mul_le_mul_of_nonneg_left (b _) (sub_nonneg.mpr ht.2))).trans_eq (by ring)

private lemma blend_joint (sm : SmoothOn 7 s u) (i : Fin k) :
    Joint 7 s (fun t => expo (blend u i t)) := by
  intro B
  have h (A) : ContDiffOn ℝ (↑(7:ℕ)) (fun z : ℝ × Args k => u z.2 A) (univ ×ˢ s) :=
    (sm A).comp contDiffOn_snd (fun _ hz => hz.2)
  exact ((contDiffOn_fst.mul (h B)).add
    ((contDiffOn_const.sub contDiffOn_fst).mul (h (B.erase i)))).exp

private lemma delete_eq (hs : IsOpen s) (hx : x ∈ s) (sm : SmoothOn 7 s u)
    (hq : q.length ≤ 6) (i : Fin k) (A) :
    mixed (q ++ [(i,none)]) u x A = mixed q u x A - mixed q u x (A.erase i) := by
  let g : SectorFn k := fun y B => u y (B.erase i)
  have sg : SmoothOn 7 s g := fun B => sm _
  rw [append]
  change mixed q (fun y B => u y B - g y B) x A = _
  rw [mixed_sub hs sm sg q (by omega) hx]
  exact congrArg (mixed q u x A - ·) (mixed_erase u q x A i)

private lemma mean (hs : IsOpen s) (hx : x ∈ s) (sm : SmoothOn 7 s u)
    (hq : q.length ≤ 6) (i : Fin k) (A) :
    ∃ t ∈ Icc (0:ℝ) 1, mixed (q ++ [(i,none)]) (expo u) x A =
      mixed q (fun y B => Real.exp (blend u i t y B) * mixed [(i,none)] u y B) x A := by
  let F := fun t => expo (blend u i t)
  let G := fun t y B => F t y B * mixed [(i,none)] u y B
  have der (t : ℝ) (y) (_ : y ∈ s) (B) : HasDerivAt (fun a => F a y B) (G t y B) t := by
    have h := ((hasDerivAt_id' t).mul_const (u y B)).add
      (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).mul_const (u y (B.erase i)))
    simpa only [F,G,expo,blend,mixed,Pi.add_apply,Pi.sub_apply,one_mul,zero_sub,
      neg_one_mul,← sub_eq_add_neg] using h.exp
  have d := parameter hs (blend_joint sm i) (G := G) der q hq hx A
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope (fun a => mixed q (F a) x A)
    (fun a => mixed q (G a) x A) zero_lt_one
    (fun a _ => (d a).continuousAt.continuousWithinAt) (fun a _ => d a)
  have e1 : F 1 = expo u := by funext y B; simp [F,expo,blend]
  have e0 : F 0 = fun y B => expo u y (B.erase i) := by funext y B; simp [F,expo,blend]
  rw [sub_zero,div_one,e1,e0,mixed_erase] at e
  refine ⟨t,Ioo_subset_Icc_self ht,?_⟩
  rw [delete_eq hs hx (expo_smooth sm) hq]
  exact e.symm

private lemma spatial_exp (hs : IsOpen s) (hx : x ∈ s) (sm : SmoothOn 7 s u)
    (i : Fin k) (d : Fin 2) (A) :
    mixed [(i,some d)] (expo u) x A = Real.exp (u x A) * mixed [(i,some d)] u x A := by
  simp only [mixed_dir]
  have h := line_diff (n := 6) hs sm hx (dir i d) A
  simpa only [mixed,expo,zero_smul,add_zero] using h.hasDerivAt.exp.deriv

lemma last_step (hs : IsOpen s) (hx : x ∈ s) (sm : SmoothOn 7 s u)
    (hE : ∀ B, Real.exp (u x B) ≤ E) (hq : q.length ≤ 6) (o : Op k) (A) :
    ∃ v : SectorFn k, SmoothOn 7 s v ∧ (∀ B, Real.exp (v x B) ≤ E) ∧
      (∀ a : List (Op k), a.length ≤ 7 → ∀ R, (∀ B, |mixed a u x B| ≤ R) →
        ∀ B, |mixed a v x B| ≤ R) ∧
      mixed (q ++ [o]) (expo u) x A =
        mixed q (fun y B => expo v y B * mixed [o] u y B) x A := by
  rcases o with ⟨i,_|d⟩
  · obtain ⟨t,ht,e⟩ := mean hs hx sm hq i A
    exact ⟨blend u i t,blend_smooth sm i t,blend_exp hE i ht,
      fun a ha _ => blend_bound hs hx sm i ht a ha,e⟩
  refine ⟨u,sm,hE,fun _ _ _ h => h,?_⟩
  rw [append]
  exact congr_on hs (fun _ hy => spatial_exp hs hy sm i d) q hx A

end Orient.Evo.MixedExp
