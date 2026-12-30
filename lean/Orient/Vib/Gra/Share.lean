import Orient.Vib.Gra.Fan

/-! Base vertex accounting for `covered`. Summing the six determinants
around one vertex cancels the transverse terms at that vertex. This avoids
recounting the opposite edge of a triangle at a pin. -/
noncomputable section
open LJ LJ.Local Orient.Rigid Finset Real
open scoped Classical
namespace Orient.Vib

def faceTerm (l q : ℝ) (S : Set Plane) (x y z : Plane) :=
  if Good l q S x ∧ Good l q S y ∧ Good l q S z ∧
    near l x y ∧ near l x z ∧ near l y z then
    |Local.cross (y-x) (z-x)|/2 else 0

def share (l q : ℝ) (S : Set Plane) (x : Plane) :=
  (∑' y : S, ∑' z : S, faceTerm l q S x y z) / (6*(√3/2)*l^2)

lemma covered_eq (p : Period) (l q : ℝ) (X : Cloud) (K : Finset Plane) :
    covered p l q X K =
      ∑ x ∈ X, if x.1 ∉ K then share l q (p.lift (points X)).val x.1 else 0 := by
  unfold covered
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  by_cases hx : x.1 ∈ K
  · simp [hx]
  simp only [share,faceTerm,hx,not_false_eq_true,true_and,ite_true]

private lemma cyc (f : Fin 6 → ℝ) : ∑ i, f (i+1) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight 1) f

variable {l q : ℝ} {S : Set Plane} {x : Plane}
namespace Fan

lemma restrict_sum (f : Fan l S x) (g : S → ℝ) (h : ∀ y : S, ¬ near l x y → g y = 0) :
    ∑' y, g y = ∑ i, g ⟨f.v i,f.mem i⟩ := by
  let e : Fin 6 ↪ S :=
    ⟨fun i => ⟨f.v i,f.mem i⟩,fun _ _ eq => f.inj (congrArg Subtype.val eq)⟩
  rw [tsum_eq_sum (s := univ.map e) (by
    intro y hy
    apply h y
    intro hn
    obtain ⟨i,hi⟩ := f.covers y y.property hn
    exact hy (mem_map.mpr ⟨i,mem_univ _,Subtype.ext hi⟩)),sum_map]
  rfl

private lemma pair_sum (f : Fan l S x) (hl : 0 < l) (h : f.tolerance ≤ 1/100)
    (hg : Good l q S x) (n : ∀ i, Good l q S (f.v i)) (i : Fin 6) :
    ∑ j, faceTerm l q S x (f.v i) (f.v j) =
      Local.cross (f.v i-x) (f.v (i+1)-x)/2 +
      Local.cross (f.v (i-1)-x) (f.v i-x)/2 := by
  have e (j : Fin 6) : faceTerm l q S x (f.v i) (f.v j) =
      (if j = i+1 then Local.cross (f.v i-x) (f.v (i+1)-x)/2 else 0) +
      (if j = i-1 then Local.cross (f.v (i-1)-x) (f.v i-x)/2 else 0) := by
    simp only [faceTerm,hg,n,f.spoke,true_and,f.adjacent hl h]
    by_cases a : j = i+1
    · subst j
      rw [ite_eq_left (Or.inl rfl),ite_eq_left rfl,ite_eq_right (by omega),add_zero,
        abs_of_pos (f.ccw i)]
    rw [ite_eq_right a]
    by_cases b : j = i-1
    · subst j
      have s := f.ccw (i-1)
      rw [sub_add_cancel] at s
      rw [ite_eq_left (Or.inr (sub_add_cancel _ _).symm),ite_eq_left rfl,zero_add,
        show Local.cross (f.v i-x) (f.v (i-1)-x) =
          -Local.cross (f.v (i-1)-x) (f.v i-x) by unfold Local.cross; ring,
        abs_neg,abs_of_pos s]
    rw [ite_eq_right b,ite_eq_right (by omega),zero_add]
  simp only [e,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

lemma share_eq (f : Fan l S x) (hl : 0 < l) (h : f.tolerance ≤ 1/100)
    (hg : Good l q S x) (n : ∀ i, Good l q S (f.v i)) (a : ℝ) :
    share l q S x = (∑ i, Local.cross (f.edge a i) (f.edge a (i+1)))/(3*√3) := by
  have inner (i : Fin 6) :
      ∑' z : S, faceTerm l q S x (f.v i) z =
        Local.cross (f.v i-x) (f.v (i+1)-x)/2 +
        Local.cross (f.v (i-1)-x) (f.v i-x)/2 := by
    rw [f.restrict_sum _ (by intro z hz; simp [faceTerm,hz])]
    exact f.pair_sum hl h hg n i
  have rev := cyc (fun i => Local.cross (f.v (i-1)-x) (f.v i-x)/2)
  simp only [add_sub_cancel_right] at rev
  rw [share,f.restrict_sum _ (by intro y hy; simp [faceTerm,hy])]
  simp only [inner,sum_add_distrib,← rev,edge_cross,← sum_div]
  field_simp
  ring

def radialSum (f : Fan l S x) (a : ℝ) := ∑ i, radial (T (eu i)) (f.edge a i)
def frameError (f : Fan l S x) (a : ℝ) := ∑ i, ‖f.edge a i-T (eu i)‖^2

private lemma wedge (d p z : Plane) (hd : ‖d‖ = 1) :
    Local.cross p z = √3/2 + (√3/2)*radial d p + (√3/2)*radial (rot6 d) z +
      (Local.cross (rot6 d) z - Local.cross d p)/2 + Local.cross (p-d) (z-rot6 d) := by
  have h : Local.cross p z = √3/2*‖d‖^2 + (√3/2)*radial d p +
      (√3/2)*radial (rot6 d) z + (Local.cross (rot6 d) z - Local.cross d p)/2 +
      Local.cross (p-d) (z-rot6 d) := by
    simp only [Local.cross,radial,inner_coord,norm_sq_coord,rot6_apply0,rot6_apply1,
      PiLp.sub_apply]
    linear_combination
      (√3/8*((d 0)^2+(d 1)^2) - (d 0*z 1-d 1*z 0)/4) *
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  simpa only [hd,one_pow,mul_one] using h

theorem share_error (f : Fan l S x) (hl : 0 < l) (h : f.tolerance ≤ 1/100)
    (hg : Good l q S x) (n : ∀ i, Good l q S (f.v i)) (a : ℝ) :
    |f.radialSum a - 3*(share l q S x-1)| ≤ f.frameError a := by
  let p := f.edge a
  let d := fun i => T (eu i)
  let u := fun i => p i-d i
  let w := ∑ i, Local.cross (u i) (u (i+1))
  have g (i) : Local.cross (p i) (p (i+1)) =
      √3/2 + (√3/2)*radial (d i) (p i) + (√3/2)*radial (d (i+1)) (p (i+1)) +
      (Local.cross (d (i+1)) (p (i+1)) - Local.cross (d i) (p i))/2 +
        Local.cross (u i) (u (i+1)) := by
    simpa only [u,d,unit_next] using wedge (d i) (p i) (p (i+1)) (unit_norm i)
  have eq : (∑ i, Local.cross (p i) (p (i+1))) = 3*√3+√3*f.radialSum a+w := by
    simp only [g,sum_add_distrib,← sum_div,sum_sub_distrib,← mul_sum,
      cyc (fun i => radial (d i) (p i)),cyc (fun i => Local.cross (d i) (p i)),
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    change _ = 3*√3+√3*(∑ i, radial (d i) (p i))+w
    unfold w
    ring
  have hw : |w| ≤ f.frameError a := by
    have e := sum_le_sum (s := univ) (fun i _ =>
      show |Local.cross (u i) (u (i+1))| ≤ (‖u i‖^2+‖u (i+1)‖^2)/2 by
        linarith [cross_bound (u i) (u (i+1)),sq_nonneg (‖u i‖-‖u (i+1)‖)])
    rw [← sum_div,sum_add_distrib,cyc (fun i => ‖u i‖^2),← two_mul,mul_div_cancel_left₀ _
      (by norm_num : (2:ℝ) ≠ 0)] at e
    exact (abs_sum_le_sum_abs _ _).trans e
  have e : f.radialSum a - 3*(share l q S x-1) = -w/√3 := by
    rw [f.share_eq hl h hg n a,eq]
    field_simp
    ring
  rw [e,abs_div,abs_neg,abs_of_pos (by positivity : 0 < √3)]
  exact (div_le_self (abs_nonneg _) (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)).trans hw

end Fan
end Orient.Vib
