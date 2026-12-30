import Orient.Evo.Lift
import Orient.Evo.Incoming

/-! Forgetting all the labels of a crystal, with a prescribed tree of
short edge errors. The root accounts for the residual factor `n`. The
unordered integral already contains the reciprocal factorial. -/
noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo

variable {ι : Type} [Fintype ι] {n : ℕ} {p : Period} {η : ℝ}

abbrev Branch (ι : Type) (n : ℕ) := (ι ≃ Fin n) × (ι → Lattice)

def place (p : Period) (x : Fin n → Plane) (b : Branch ι n) (i : ι) :=
  x (b.1 i) + p.shift (b.2 i)

def bare (x : Fin n → Plane) : Cloud := Finset.univ.image fun i => (x i,∅)

def physical (p : Period) (y : ι → Plane) : Cloud :=
  Finset.univ.image fun i => (p.wrap (y i),∅)

lemma place_eq {x : Fin n → Plane} (hx : ∀ i, x i ∈ p.domain) (b : Branch ι n) :
    physical p (place p x b) = bare x := by
  have e (i) : p.wrap (place p x b i) = x (b.1 i) := by
    obtain ⟨h,v,hv⟩ := p.wrap_spec (place p x b i)
    have a := eq_sub_iff_add_eq.mpr hv.symm
    have l : v = b.2 i := p.unique_shift (y := place p x b i)
      (by rwa [← a]) (by simp [place,hx])
    rw [a,l,place,add_sub_cancel_right]
  ext a
  simp only [physical,bare,Finset.mem_image,Finset.mem_univ,true_and,e]
  exact ⟨fun ⟨i,h⟩ => ⟨b.1 i,h⟩,fun ⟨i,h⟩ => ⟨b.1.symm i,by simpa⟩⟩

structure TreeFit (p : Period) (η : ℝ) (H : (ι → Plane) → ℝ≥0∞) where
  root : ι
  parent : ι → ι
  reach : ∀ i, ∃ k : ℕ, parent^[k] i = root
  target : ι → Plane
  sep : ∀ y, H y ≠ 0 → separated p η (physical p y)
  short : ∀ y, H y ≠ 0 → ∀ i, ‖y i-target i‖ < p.L/2
  edge : ∀ y, H y ≠ 0 → ∀ i, ‖y i-y (parent i)-(target i-target (parent i))‖ ≤ η/3

variable {H : (ι → Plane) → ℝ≥0∞}

lemma TreeFit.unique (t : TreeFit p η H) (hη : 0 < η)
    {x : Fin n → Plane} (hx : ∀ i, x i ∈ p.domain) (inj : Function.Injective x)
    {u v : Branch ι n} (hu : H (place p x u) ≠ 0) (hv : H (place p x v) ≠ 0)
    (root : u.1 t.root = v.1 t.root) : u = v := by
  let y := place p x u
  let z := place p x v
  have s := t.sep y hu
  rw [show physical p y = bare x from place_eq hx u] at s
  have sh (i) (e : u.1 i = v.1 i) : u.2 i = v.2 i := by
    by_contra ne
    have b : p.L ≤ ‖y i-z i‖ := by
      unfold y z place
      rw [e,add_sub_add_left_eq_sub,← p.shift_sub,Period.shift,LinearIsometryEquiv.norm_map]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [norm_triPoint_sq]
      exact le_mul_of_one_le_right (sq_nonneg _) (one_le_hexNat ⟨_,sub_ne_zero.mpr ne⟩)
    have small := (norm_sub_le (y i-t.target i) (z i-t.target i)).trans_lt
      (add_lt_add (t.short y hu i) (t.short z hv i))
    rw [sub_sub_sub_cancel_right] at small
    linarith
  have eq (i) : u.1 i = v.1 i := by
    obtain ⟨k,hk⟩ := t.reach i
    induction k generalizing i with
    | zero => change i = _ at hk; rwa [hk]
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      have e := ih (t.parent i) hk
      have g : y (t.parent i) = z (t.parent i) := by unfold y z place; rw [e,sh _ e]
      have d := (norm_sub_le _ _).trans
        (add_le_add (t.edge y hu i) (t.edge z hv i))
      rw [sub_sub_sub_cancel_right,g,sub_sub_sub_cancel_right] at d
      by_contra n
      have mem (j) : (x j,(∅:Bits)) ∈ bare x :=
        Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
      have a := s _ (mem (u.1 i)) _ (mem (v.1 i))
        (fun h => n (inj (congrArg Prod.fst h)))
      have b := a.trans_le (p.sep_le _ _ (u.2 i-v.2 i))
      change η < ‖x (u.1 i)-x (v.1 i)+p.shift (u.2 i-v.2 i)‖ at b
      rw [p.shift_sub,← add_sub_add_comm] at b
      change η < ‖y i-z i‖ at b
      linarith
  exact Prod.ext (Equiv.ext eq) (funext fun i => sh i (eq i))

lemma sum_integral {α β : Type} [MeasurableSpace α] {μ : Measure α}
    (f : β → α → ℝ≥0∞) :
    ∑' b, ∫⁻ x, f b x ∂μ ≤ ∫⁻ x, ∑' b, f b x ∂μ := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro T
  refine le_trans ?_ (lintegral_mono fun x => ENNReal.sum_le_tsum (s := T) (f := fun b => f b x))
  induction T using Finset.induction_on with
  | empty => simp
  | @insert b T h ih =>
    simp only [Finset.sum_insert h]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

private def cell (p : Period) (m : ι → Lattice) : Set (ι → Plane) :=
  {y | ∀ i, y i - p.shift (m i) ∈ p.domain}

private lemma branch_integral (p : Period) (b : Branch ι n) (H : (ι → Plane) → ℝ≥0∞) :
    ∫⁻ x : Fin n → Plane in univ.pi (fun _ => p.domain), H (place p x b) =
      ∫⁻ y in cell p b.2, H y := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : ι => Plane) b.1.symm
  let d := fun i => p.shift (b.2 i)
  let a := Homeomorph.addRight d
  have g := (measurePreserving_add_right volume d).comp
    (volume_measurePreserving_piCongrLeft (fun _ : ι => Plane) b.1.symm)
  have u := g.setLIntegral_comp_preimage_emb
    (a.isClosedEmbedding.measurableEmbedding.comp e.measurableEmbedding) H (cell p b.2)
  have l (x : Fin n → Plane) (i : ι) : e x i = x (b.1 i) := by
    have t : e x (b.1.symm (b.1 i)) = x (b.1 i) :=
      Equiv.piCongrLeft_apply_apply (P := fun _ : ι => Plane) b.1.symm x (b.1 i)
    rwa [Equiv.symm_apply_apply] at t
  have eq : (fun x => e x + d) = fun x => place p x b := by
    funext x i
    exact congrArg (· + d i) (l x i)
  have pre : (fun x => place p x b) ⁻¹' cell p b.2 = univ.pi fun _ => p.domain := by
    ext x
    simp only [mem_preimage,cell,mem_ofPred_eq,place,add_sub_cancel_right,mem_pi,mem_univ,
      forall_true_left]
    constructor
    · intro h j
      obtain ⟨i,rfl⟩ := b.1.surjective j
      exact h i
    exact fun h i => h _
  change ∫⁻ x in (fun x => e x + d) ⁻¹' cell p b.2, H (e x + d) = _ at u
  simp only [show ∀ x, e x + d = place p x b from congrFun eq,pre] at u
  exact u

private lemma cover (p : Period) (H : (ι → Plane) → ℝ≥0∞) :
    (∫⁻ y, H y) ≤ ∑' m : ι → Lattice, ∫⁻ y in cell p m, H y := by
  have eq : (⋃ m : ι → Lattice, cell p m) = univ := by
    ext y
    refine iff_of_true ?_ (mem_univ _)
    choose m hm using fun i => (p.wrap_spec (y i)).2
    refine mem_iUnion.mpr ⟨m,fun i => ?_⟩
    rw [← eq_sub_iff_add_eq.mpr (hm i).symm]
    exact (p.wrap_spec _).1
  simpa only [eq,Measure.restrict_univ] using
    (lintegral_iUnion_le (μ := volume) (cell (ι := ι) p) H)

private lemma bare_le (k : ℕ) (p : Period) (n : ℕ) (W : Cloud → ℝ≥0∞) :
    (n.factorial:ℝ≥0∞)⁻¹ * (∫⁻ x : Fin n → Plane in univ.pi (fun _ => p.domain), W (bare x))
      ≤ integrate k p.domain W := by
  unfold integrate
  refine le_trans ?_ (ENNReal.le_tsum n)
  refine mul_le_mul_of_nonneg_left (lintegral_mono fun x => ?_) (by positivity)
  apply le_trans _ (Finset.single_le_sum (fun _ _ => bot_le)
    (Finset.mem_univ (fun _ : Fin n => fun _ : Fin k => false)))
  simp [bare]

/-- Labelled physical integral bounded by the unordered coloured integral.
No Borel representative of the labelled integrand is needed for this direction. -/
theorem forget (t : TreeFit p η H) (hη : 0 < η) (W : Cloud → ℝ≥0∞) (k : ℕ)
    (h : ∀ y, H y ≤ W (physical p y)) :
    (∫⁻ y, H y) ≤ Fintype.card ι * integrate k p.domain W := by
  let n := Fintype.card ι
  let D : Set (Fin n → Plane) := univ.pi fun _ => p.domain
  let F := fun b : Branch ι n => fun x => H (place p x b)
  have u : (n.factorial:ℝ≥0∞) * (∫⁻ y, H y) ≤
      ∑' b : Branch ι n, ∫⁻ x in D, F b x := by
    erw [ENNReal.tsum_prod (f := fun (e : ι ≃ Fin n) (m : ι → Lattice) =>
      ∫⁻ x in D, F (e,m) x),tsum_fintype]
    have c : Fintype.card (ι ≃ Fin n) = n.factorial := Fintype.card_equiv (Fintype.equivFin ι)
    rw [← c,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    refine Finset.sum_le_sum fun e _ => (cover p H).trans_eq ?_
    exact tsum_congr fun m => (branch_integral p (e,m) H).symm
  have v : (∫⁻ x in D, ∑' b : Branch ι n, F b x) ≤ (n:ℝ≥0∞) *
      ∫⁻ x in D, W (bare x) := by
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    apply lintegral_mono_ae
    have md : MeasurableSet D := MeasurableSet.univ_pi fun _ => p.domain_measurable
    filter_upwards [ae_restrict_mem md,ae_restrict_of_ae (ae_injective n)] with x hx inj
    have d (i) := hx i (mem_univ _)
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun T => ?_
    let A := T.filter fun b => F b x ≠ 0
    have card : A.card ≤ n := by
      have q := Finset.card_le_card_of_injOn (s := A) (t := Finset.univ)
        (fun b => b.1 t.root) (fun _ _ => Finset.mem_univ _) (fun _ hb _ hc =>
          t.unique hη d inj (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2)
      simpa using q
    rw [← Finset.sum_filter_ne_zero]
    refine (Finset.sum_le_card_nsmul A (fun b => F b x) (W (bare x)) (fun b _ =>
      (h _).trans_eq (congrArg W (place_eq d b)))).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (by positivity)
  have b := (u.trans (sum_integral F)).trans v
  have fact : (n.factorial : ℝ≥0∞) ≠ 0 := by positivity
  have l := mul_le_mul_of_nonneg_left b (show 0 ≤ (n.factorial:ℝ≥0∞)⁻¹ from bot_le)
  rw [← mul_assoc,ENNReal.inv_mul_cancel fact (by finiteness),one_mul,mul_left_comm] at l
  exact l.trans (mul_le_mul_of_nonneg_left (bare_le k p n W) (by positivity))

end Orient.Evo
