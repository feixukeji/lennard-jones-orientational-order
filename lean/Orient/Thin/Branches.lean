import Orient.Thin.StarIntegral

/-! Peeling an integration variable carrying external labels. A label
either moves to the parent or joins the star of another label. -/
noncomputable section
open MeasureTheory Finset LJ
open scoped Classical ENNReal
namespace Orient.Thin.Cluster
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {p : Period}
  {B : Finset ι} {v : ι} {f : ι → ι} {T D : Finset κ}
  {g : κ → ι} {z : κ → Plane}

def branches (p : Period) (f : ι → ι) (B : Finset ι)
    (z : κ → Plane) (g : κ → ι) (T : Finset κ) (y : ι → Plane) :=
  (∏ i ∈ B, bond p (y i) (y (f i))) * ∏ j ∈ T, bond p (y (g j)) (z j)

def advance (f : ι → ι) (g : κ → ι) (v : ι) (j : κ) := if g j = v then f v else g j

def Carry (g : κ → ι) (v : ι) (T D : Finset κ) :=
  D ⊆ T ∧ ∀ j ∈ T, j ∈ D ↔ g j = v

omit [DecidableEq ι] [DecidableEq κ] in
lemma branches_meas (p : Period) (f : ι → ι) (B : Finset ι)
    (z : κ → Plane) (g : κ → ι) (T : Finset κ) :
    Measurable (branches p f B z g T) :=
  (measurable_fun_prod B fun i _ => bond_meas p
    (measurable_pi_apply i) (measurable_pi_apply (f i))).mul
    (measurable_fun_prod T fun j _ => bond_meas p (measurable_pi_apply (g j)) measurable_const)

lemma Carry.split (hd : Carry g v T D) (hv : v ∈ B) (hl : ∀ i ∈ B, f i ≠ v)
    (p : Period) (z : κ → Plane) (y : ι → Plane) (u : Plane) :
    branches p f B z g T (Function.update y v u) =
      (bond p u (y (f v)) * rays p z D u) *
        branches p f (B.erase v) z (advance f g v) (T \ D) y := by
  let t := Function.update y v u
  have h1 : (∏ i ∈ B, bond p (t i) (t (f i))) = bond p u (y (f v)) *
      ∏ i ∈ B.erase v, bond p (y i) (y (f i)) := by
    rw [← mul_prod_erase _ _ hv]
    unfold t
    rw [Function.update_self,Function.update_of_ne (hl _ hv)]
    exact congrArg _ (prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (mem_erase.mp hi).1,
        Function.update_of_ne (hl _ (mem_erase.mp hi).2)])
  have h2 : (∏ j ∈ T, bond p (t (g j)) (z j)) =
      (∏ j ∈ T \ D, bond p (y (advance f g v j)) (z j)) * rays p z D u := by
    rw [← prod_sdiff hd.1]
    refine congrArg₂ (· * ·) (prod_congr rfl fun j hj => ?_) (prod_congr rfl fun j hj => ?_)
    · obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
      have he := mt (hd.2 j hj).mpr hn
      simp [t,advance,he,Function.update_of_ne]
    · simp [t,(hd.2 j (hd.1 hj)).mp hj]
  unfold branches
  rw [h1,h2]
  ac_rfl

lemma Carry.rebuild (hd : Carry g v T D) (p : Period) (z : κ → Plane)
    (f : ι → ι) (B : Finset ι) (y : ι → Plane) :
    rays p z D (y (f v)) * branches p f B z (advance f g v) (T \ D) y =
      branches p f B z (advance f g v) T y := by
  unfold branches
  rw [← prod_sdiff hd.1,mul_left_comm,mul_comm (rays _ _ _ _)]
  refine congrArg _ (congrArg _ (prod_congr rfl fun j hj => ?_))
  simp [advance,(hd.2 j (hd.1 hj)).mp hj]

lemma Carry.select (hd : Carry g v T D) (p : Period) (z : κ → Plane)
    (f : ι → ι) (B : Finset ι) (y : ι → Plane) {i : κ} (hi : i ∈ D) :
    bond p (y (f v)) (z i) * branches p f B z (advance f g v) (T \ D) y =
      branches p f B z (advance f g v) (insert i (T \ D)) y := by
  unfold branches
  rw [prod_insert (by simp [hi]),mul_left_comm,advance,ite_eq_left ((hd.2 i (hd.1 hi)).mp hi)]

lemma Carry.reduce (hd : Carry g v T D) (hp : 4 < p.L) (hv : v ∈ B) (hl : ∀ i ∈ B, f i ≠ v)
    (z : κ → Plane) (y : ι → Plane) :
    let G := branches p f (B.erase v) z (advance f g v)
    (∫⁻ u, branches p f B z g T (Function.update y v u) ∂row p) ≤
      starCost D.card * (G T y + ∑ i ∈ D, starPrice p z D i * G (insert i (T \ D)) y) := by
  intro G
  simp_rw [hd.split hv hl]
  have hm : Measurable (fun u => bond p u (y (f v)) * rays p z D u) :=
    (bond_meas p measurable_id measurable_const).mul (measurable_fun_prod _ fun _ _ =>
      bond_meas p measurable_id measurable_const)
  rw [lintegral_mul_const _ hm]
  refine (mul_le_mul_left (star_with_parent hp D z (y (f v))) _).trans ?_
  rw [mul_assoc,add_mul,sum_mul,hd.rebuild]
  exact le_of_eq (congrArg _ (congrArg _ (sum_congr rfl fun i hi => by
    rw [mul_assoc,hd.select _ _ _ _ _ hi])))

omit [DecidableEq ι] in
lemma Carry.promote (hd : Carry g v T D) {i : κ} (hi : i ∈ D) {w : ℝ≥0∞}
    (h : Span p z (insert i (T \ D)) w) : Span p z T (starPrice p z D i * w) := by
  have hdis : Disjoint (D.erase i) (insert i (T \ D)) := by
    rw [disjoint_insert_right]
    exact ⟨notMem_erase _ _,disjoint_sdiff_self_right.mono_left (erase_subset _ _)⟩
  have h1 := h.star (mem_insert_self i _) hdis
  rw [union_insert,← insert_union,insert_erase hi,union_sdiff_of_subset hd.1] at h1
  simp only [starPrice,rays,bond_symm p (z i)]
  exact h1

end Orient.Thin.Cluster
