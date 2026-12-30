import Orient.Rec.Analytic

/-! At a failed centre the entire star neighbourhood is frozen. Hence
at the conditional mean its failure either persists or contributes at
least the current tolerance squared to the analytic error. -/
noncomputable section
open LJ Set Filter
open scoped Classical
namespace Orient.Rec
open Concrete Code

variable {p : Period} {b : Record} {r : Run} {j : ℕ} {X : Cloud} {y : b.Space}

private lemma agree_near {ℓ q : ℝ} {S T : Set Plane} {x : Plane} (h : Good ℓ q T x)
    (hx : x ∈ S) (e : ∀ z, near ℓ x z → (z ∈ S ↔ z ∈ T)) : Good ℓ q S x := by
  obtain ⟨v,hi,hm,ha,t⟩ := h.2
  exact ⟨hx,v,hi,fun i => ⟨(e _ (hm i).2).mpr (hm i).1,(hm i).2⟩,
    fun z hz hn => ha z ((e z hn).mp hz) hn,t⟩

lemma wrap_mem_support {z : Plane} (h : (p.wrap z,∅) ∈ X) : z ∈ support p X := by
  obtain ⟨i,hi⟩ := (p.wrap_spec z).2
  exact mem_iUnion₂.mpr ⟨_,⟨⟨_,h,rfl⟩,(p.wrap_spec _).1⟩,i,(add_comm _ _).trans hi.symm⟩

lemma fixed_mem (hp : b.K = Finset.univ.image (fun i => p.wrap (b.pin i)))
    {x : Plane} (hx : x ∈ b.K) (y : b.Space) : (x,∅) ∈ b.placed p y := by
  rw [hp] at hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)

lemma failures_fixed (hx : r.admissible j p X) {a} (ha : a ∈ X)
    (bad : ¬Good (r.spacing j) (r.a.tol j) (support p X) a.1)
    {z : Plane} (hz : z ∈ X.image Prod.fst) (hd : sepDist p z a.1 ≤ 2*r.spacing j) :
    z ∈ fixed r j p X := by
  refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,a.1,
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha,bad⟩),?_⟩)
  exact hd.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) r.a.buffer])
    (spacing_pos hx).le)

lemma failures_persist (hx : r.admissible j p X) (hk : b.K = fixed r j p X)
    (hp : b.K = Finset.univ.image (fun i => p.wrap (b.pin i)))
    (hb : b.placed p b.lift = X.image (fun x => (x.1,∅)))
    (he : r.a.ε ≤ 1/4) (rel : b.rel p r.a.ε b.lift y)
    {a} (ha : a ∈ X) (bad : ¬Good (r.spacing j) (r.a.tol j) (support p X) a.1) :
    (a.1,∅) ∈ b.placed p y ∧
      ¬Good (r.spacing j) (r.a.tol j) (support p (b.placed p y)) a.1 := by
  have hl := spacing_pos hx
  have hd := (hx.2.2.2.1 _ ha).1
  have ma : a.1 ∈ b.K := hk.symm ▸ failures_fixed hx ha bad
    (Finset.mem_image_of_mem _ ha) (by rw [p.sep_self]; positivity)
  refine ⟨fixed_mem hp ma y,fun g => bad (agree_near g ?_ ?_)⟩
  · exact mem_iUnion₂.mpr ⟨a.1,⟨⟨a,ha,rfl⟩,hd⟩,0,by simp⟩
  intro z hn
  have hdist := (p.sep_le_norm _ _).trans hn.2
  constructor
  · intro hz
    obtain ⟨v,hv,hv'⟩ := support_wrap hz
    apply wrap_mem_support
    apply fixed_mem hp
    rw [hk]
    apply failures_fixed hx ha bad (Finset.mem_image.mpr ⟨v,hv,hv'⟩)
    rw [← p.wrap_eq hd,p.sep_wrap]
    linarith
  intro hz
  rw [← Record.range_copies] at hz
  obtain ⟨i,rfl⟩ := hz
  rw [Record.sep_copies] at hdist
  have fa : ∃ m, p.wrap (b.pin m) = a.1 := by simpa [hp] using ma
  obtain ⟨m,hm⟩ := fa
  have w := Record.rel_lower rel (by linarith) i.1 (.inl m)
  change (1-r.a.ε)*sepDist p (b.pos b.lift i.1) (b.pin m) ≤
    sepDist p (b.pos y i.1) (b.pin m) at w
  rw [← p.sep_wrap (b.pos b.lift i.1),← p.sep_wrap (b.pos y i.1),hm] at w
  have t : sepDist p (p.wrap (b.pos y i.1)) a.1 ≤ 13/10*r.spacing j := by
    rw [← p.wrap_eq hd,p.sep_wrap]
    exact hdist
  have u : sepDist p (p.wrap (b.pos b.lift i.1)) a.1 ≤ 2*r.spacing j := by
    linarith [mul_le_mul_of_nonneg_right he (p.sep_nonneg (p.wrap (b.pos b.lift i.1)) a.1)]
  have old : b.particle p b.lift i.1 ∈ b.placed p b.lift := by
    rw [Record.placed_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [hb] at old
  obtain ⟨v,hv,ev⟩ := Finset.mem_image.mp old
  have pin : p.wrap (b.pos b.lift i.1) ∈ fixed r j p X :=
    failures_fixed hx ha bad (Finset.mem_image.mpr ⟨v,hv,(Prod.mk.inj ev).1⟩) u
  rw [← hk,hp] at pin
  obtain ⟨k,_,ek⟩ := Finset.mem_image.mp pin
  obtain ⟨l,el⟩ := (p.wrap_spec (b.pos b.lift i.1)).2
  obtain ⟨n,en⟩ := (p.wrap_spec (b.pin k)).2
  have e : b.pos b.lift i.1 - b.pin k + p.shift (n-l) = 0 := by
    rw [p.shift_sub,el,en,ek]
    abel
  have d := rel i.1 (.inl k) (n-l)
  simp only [Record.pos,Sum.elim_inl,sub_self,sub_zero] at d
  change ‖b.pos y i.1-b.pos b.lift i.1‖ ≤ r.a.ε*‖b.pos b.lift i.1-b.pin k+p.shift (n-l)‖ at d
  rw [e,norm_zero,mul_zero] at d
  have ee := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm d (norm_nonneg _)))
  have ez : b.copies p y i = b.copies p b.lift i := by simp only [Record.copies,ee]
  rw [ez]
  exact mem_iUnion₂.mpr ⟨v.1,⟨⟨v,hv,rfl⟩,(hx.2.2.2.1 _ hv).1⟩,l+i.2,by
    change p.shift (l+i.2)+v.1 = b.pos b.lift i.1+p.shift i.2
    rw [p.shift_add,el,show v.1 = p.wrap (b.pos b.lift i.1) from (Prod.mk.inj ev).1]
    abel⟩

lemma good_mono {ℓ u v : ℝ} {S : Set Plane} {x : Plane} (g : Good ℓ u S x)
    (e : u ≤ v) : Good ℓ v S x := by
  obtain ⟨a,f,b,c,d,t⟩ := g
  exact ⟨a,f,b,c,d,fun i => ⟨(t i).1.trans e,(t i).2.1.trans e,(t i).2.2⟩⟩

lemma failure_mass {ℓ q τ : ℝ} {Z : Cloud} {F : Cloud}
    (h : F ⊆ Z) (f : ∀ a ∈ F, ¬ Good ℓ q (support p Z) a.1) (lo : 0 ≤ q) (hi : q ≤ 1) :
    F.card * q^2 ≤ deviation p ℓ τ Z + failed p ℓ τ Z := by
  let G (a : Plane × Bits) := Good ℓ τ (support p Z) a.1
  let D (a : Plane × Bits) := if G a then (sInf {v | Good ℓ v (support p Z) a.1})^2 else 0
  have e : (failed p ℓ τ Z:ℝ) = ∑ a ∈ Z, if ¬ G a then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [e]
  change _ ≤ ∑ a ∈ Z, D a + _
  rw [← Finset.sum_add_distrib,← nsmul_eq_mul,← Finset.sum_const]
  refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg h ?_)
  · intro a ha
    unfold D
    by_cases g : G a
    · rw [ite_eq_left g,ite_eq_right (not_not.mpr g),add_zero]
      exact pow_le_pow_left₀ lo (le_csInf ⟨τ,g⟩ (fun v hv =>
        le_of_not_gt (fun e => f _ ha (good_mono hv e.le)))) _
    rw [ite_eq_right g,ite_eq_left g,zero_add]
    exact pow_le_one₀ lo hi
  intro a _ _
  unfold D
  split_ifs <;> positivity

def FailBudget (a : Params) := 0 < a.τ ∧ 2/(a.τ/4)^2 ≤ a.geometryBound

lemma fail_budget (w : Window) : ∀ᶠ a in table w, FailBudget a := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  filter_upwards [after (by decide : 15 < 26) (fun h => 2/((h 7)⁻¹/4)^2)
    (by intro h j hj x; simp [Function.update_of_ne (by omega : 7 ≠ j)]),
    knobs_large (by decide : 7 < 26) 0] with h hh he
  exact .of_forall fun _ _ _ => ⟨inv_pos.mpr he,hh.le⟩

lemma failure_charge (hx : r.admissible j p X) (hk : b.K = fixed r j p X)
    (hp : b.K = Finset.univ.image (fun i => p.wrap (b.pin i)))
    (hb : b.placed p b.lift = X.image (fun x => (x.1,∅)))
    (hη : 0 < r.a.η) (he : r.a.ε ≤ 1/4) (ht : r.a.tol j ≤ 1)
    (h : FailBudget r.a) (rel : b.rel p r.a.ε b.lift y) :
    let Y := b.placed p y
    (failed p (r.spacing j) (r.a.tol j) X:ℝ) ≤ r.a.geometryBound/2 *
      (deviation p (r.spacing j) r.a.analytic Y + failed p (r.spacing j) r.a.analytic Y) := by
  intro Y
  let A := X.filter fun x => ¬Good (r.spacing j) (r.a.tol j) (support p X) x.1
  let F := A.image fun x => (x.1,(∅:Bits))
  have ef : F.card = A.card := Finset.card_image_of_injOn fun _ ha _ hb e =>
    fst_inj hη hx.2.2.2.2 (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 (Prod.mk.inj e).1
  have t := h.1
  have lo : r.a.τ/4 ≤ r.a.tol j := by
    unfold Params.tol
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr
      ((div_le_one (by positivity)).mpr (by simp))))
  have g (x) (m : x ∈ F) : x ∈ Y ∧ ¬Good (r.spacing j) (r.a.τ/4) (support p Y) x.1 := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨a₁,a₂⟩ := Finset.mem_filter.mp ha
    obtain ⟨m,n⟩ := failures_persist hx hk hp hb he rel a₁ a₂
    exact ⟨m,fun u => n (good_mono u lo)⟩
  have v := failure_mass (τ := r.a.analytic) (show F ⊆ Y from fun x m => (g x m).1)
    (fun x m => (g x m).2) (by positivity) (lo.trans ht)
  rw [ef] at v
  have bnd := (div_le_iff₀ (by positivity : 0 < (r.a.τ/4)^2)).mp h.2
  have gp := le_trans (by positivity : 0 ≤ 2/(r.a.τ/4)^2) h.2
  change (A.card:ℝ) ≤ _
  linarith only [mul_le_mul_of_nonneg_left v gp,mul_le_mul_of_nonneg_right bnd
    (Nat.cast_nonneg (α := ℝ) A.card)]

end Orient.Rec
