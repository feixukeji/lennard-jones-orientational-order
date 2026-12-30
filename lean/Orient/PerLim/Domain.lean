import Orient.PerLim.Stars

/-! The half-open fundamental domain and the change of variables for an
observation window crossing any number of its cuts. -/
noncomputable section
open MeasureTheory Set LJ LJ.Local LJ.Exp
open scoped ENNReal
namespace Orient.Period

variable (p : Period)
@[simp] lemma shift_zero : p.shift 0 = 0 := by simp [shift,triPoint_zero]
lemma shift_add (v w) : p.shift (v+w) = p.shift v + p.shift w := by
  simp only [shift,triPoint_add,map_add]
lemma shift_sub (v w) : p.shift (v-w) = p.shift v - p.shift w := by
  simp only [shift,← triPoint_sub,map_sub]
lemma shift_neg (v) : p.shift (-v) = -p.shift v := by
  simpa using p.shift_sub 0 v

lemma shift_lower {v : ℤ × ℤ} (hv : v ≠ 0) : p.L ≤ ‖p.shift v‖ := by
  have h := mul_le_mul_of_nonneg_left (one_le_hexNat ⟨v,hv⟩) (sq_nonneg p.L)
  rw [shift, LinearIsometryEquiv.norm_map]
  have e := norm_triPoint_sq p.L v
  change p.L^2 * 1 ≤ p.L^2 * (OAI.SharpPlanar.hexNat v : ℝ) at h
  nlinarith [norm_nonneg (triPoint p.L v)]

lemma domain_eq : p.domain = (rotP p.angle).symm ⁻¹' fdom p.L := by
  have h := p.pos
  have h3 : 0 < Real.sqrt 3 := by positivity
  have coords (s t : ℝ) :
      let y := (rotP p.angle).symm (s • p.shift (1,0) + t • p.shift (0,1))
      y 1 = t * (√3 / 2 * p.L) ∧ y 0 - y 1 / √3 = s * p.L := by
    dsimp only [shift]
    rw [map_add,map_smul,map_smul, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply]
    constructor <;> simp [triPoint] <;> field_simp <;> first | ring1 | simp
  ext x
  constructor
  · rintro ⟨s,hs,t,ht,rfl⟩
    change _ ∈ fdom p.L
    unfold fdom
    rw [mem_ofPred_eq, (coords s t).2, (coords s t).1]
    exact ⟨⟨mul_nonneg ht.1 (by positivity),mul_lt_of_lt_one_left (by positivity) ht.2⟩,
      mul_nonneg hs.1 h.le,mul_lt_of_lt_one_left h hs.2⟩
  · let y := (rotP p.angle).symm x
    let s := (y 0 - y 1 / √3) / p.L
    let t := y 1 / (√3 / 2 * p.L)
    intro hx
    change y ∈ fdom p.L at hx
    have hD : 0 < √3 / 2 * p.L := by positivity
    refine ⟨s,⟨div_nonneg hx.2.1 h.le,(div_lt_one h).mpr hx.2.2⟩,
      t,⟨div_nonneg hx.1.1 hD.le,(div_lt_one hD).mpr hx.1.2⟩,?_⟩
    apply (rotP p.angle).symm.injective
    have e := (coords s t).1.trans (div_mul_cancel₀ _ hD.ne')
    have e' := (coords s t).2.trans (div_mul_cancel₀ _ h.ne')
    rw [e] at e'
    ext i
    fin_cases i
    · exact (sub_left_injective e').symm
    · exact e.symm

lemma measurable_domain : MeasurableSet p.domain := by
  rw [p.domain_eq]
  exact (rotP p.angle).symm.continuous.measurable (measurableSet_fdom _)

lemma bounded_domain : Bornology.IsBounded p.domain := by
  refine (Metric.isBounded_closedBall (x := (0 : Plane))
    (r := ‖p.shift (1,0)‖ + ‖p.shift (0,1)‖)).subset ?_
  rintro x ⟨s,hs,t,ht,rfl⟩
  apply mem_closedBall_zero_iff.mpr
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hs.1,Real.norm_of_nonneg ht.1]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hs.2.le)
    (mul_le_of_le_one_left (norm_nonneg _) ht.2.le)

def index (x : Plane) : ℤ × ℤ :=
  let z := (rotP p.angle).symm x
  (⌊(z 0 - z 1 / √3) / p.L⌋, ⌊z 1 / (√3 / 2 * p.L)⌋)
def fold (x : Plane) := x - p.shift (p.index x)

lemma mem_domain_iff (x : Plane) (v) : x - p.shift v ∈ p.domain ↔ v = p.index x := by
  rw [p.domain_eq, mem_preimage,map_sub,shift, LinearIsometryEquiv.symm_apply_apply]
  exact mem_fdom_iff p.pos _ _

lemma fold_mem (x) : p.fold x ∈ p.domain := (p.mem_domain_iff x _).mpr rfl

lemma fold_add (x : Plane) (v) : p.fold (x + p.shift v) = p.fold x := by
  have h : (x + p.shift v) - p.shift (p.index x + v) = p.fold x := by
    rw [p.shift_add,add_sub_add_right_eq_sub]; rfl
  have he := (p.mem_domain_iff (x+p.shift v) _).mp (h.symm ▸ p.fold_mem x :
    (x + p.shift v) - p.shift (p.index x + v) ∈ p.domain)
  unfold fold
  rw [← he]
  exact h

lemma fold_id {x : Plane} (hx : x ∈ p.domain) : p.fold x = x := by
  have h := (p.mem_domain_iff x 0).mp (by simpa using hx)
  simp [fold,← h]

lemma unique {x y : Plane} (hx : x ∈ p.domain) (hy : y ∈ p.domain)
    {v w} (h : x + p.shift v = y + p.shift w) : x = y ∧ v = w := by
  have e := congrArg p.fold h
  rw [p.fold_add,p.fold_add,p.fold_id hx,p.fold_id hy] at e
  subst y
  refine ⟨rfl,?_⟩
  by_contra hne
  have h1 := p.shift_lower (sub_ne_zero.mpr hne)
  rw [p.shift_sub,add_left_cancel h,sub_self,norm_zero] at h1
  exact p.pos.not_ge h1

lemma measurable_fold : Measurable p.fold := by
  have hi : Measurable p.index := by
    apply measurable_to_countable'
    intro v
    have e : p.index ⁻¹' {v} = (fun x => x - p.shift v) ⁻¹' p.domain := by
      ext x; simp only [mem_preimage,mem_singleton_iff,p.mem_domain_iff,eq_comm]
    rw [e]
    exact (measurable_id.sub_const _) p.measurable_domain
  exact measurable_id.sub ((measurable_of_countable p.shift).comp hi)

def SmallWindow (Λ : Set Plane) : Prop := ∀ x ∈ Λ, ∀ y ∈ Λ, ‖x-y‖ < p.L

lemma small_inj {Λ : Set Plane} (h : p.SmallWindow Λ) : InjOn p.fold Λ := by
  intro x hx y hy he
  have e : x-y = p.shift (p.index x - p.index y) := by
    rw [p.shift_sub]
    unfold fold at he
    calc x-y = (x - p.shift (p.index x)) + p.shift (p.index x) - y := by abel
      _ = _ := by rw [he]; abel
  by_cases hi : p.index x = p.index y
  · rw [hi,sub_self,p.shift_zero] at e
    exact sub_eq_zero.mp e
  · exact False.elim ((h x hx y hy).not_ge (e.symm ▸ p.shift_lower (sub_ne_zero.mpr hi)))

lemma small_square (z : Plane) {s : ℝ} (hs : 4*s < p.L) :
    p.SmallWindow (Local.square z s) := by
  intro x hx y hy
  refine lt_of_le_of_lt (b := 2*s) (norm_le_of_coord ?_) ?_
  · intro i
    rw [PiLp.sub_apply]
    apply abs_le.mpr
    constructor <;> linarith [(hx i).1,(hy i).2,(hy i).1,(hx i).2]
  · linarith [(hx 0).1,(hx 0).2]

lemma measurable_image {Λ : Set Plane} (hΛ : MeasurableSet Λ) :
    MeasurableSet (p.fold '' Λ) := by
  have e : p.fold '' Λ = p.domain ∩ ⋃ v, (fun x => x+p.shift v) ⁻¹' Λ := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨p.fold_mem x,mem_iUnion.mpr ⟨p.index x,by simpa [fold] using hx⟩⟩
    · rintro ⟨hy,h⟩
      obtain ⟨v,hv⟩ := mem_iUnion.mp h
      exact ⟨y+p.shift v,hv,(p.fold_add _ _).trans (p.fold_id hy)⟩
  rw [e]
  exact p.measurable_domain.inter (MeasurableSet.iUnion fun _ => (measurable_id.add_const _) hΛ)

lemma preserving {Λ : Set Plane} (hΛ : MeasurableSet Λ) (hs : p.SmallWindow Λ) :
    MeasurePreserving p.fold (volume.restrict Λ) (volume.restrict (p.fold '' Λ)) := by
  refine ⟨p.measurable_fold,?_⟩
  ext A hA
  rw [Measure.map_apply p.measurable_fold hA,Measure.restrict_apply hA,
    Measure.restrict_apply (p.measurable_fold hA)]
  let U := fun v => {x | x - p.shift v ∈ A ∩ p.domain ∧ x ∈ Λ}
  let V := fun v => {y | y ∈ A ∩ p.domain ∧ y + p.shift v ∈ Λ}
  have mU (v) : MeasurableSet (U v) :=
    ((measurable_id.sub_const _) (hA.inter p.measurable_domain)).inter hΛ
  have mV (v) : MeasurableSet (V v) :=
    (hA.inter p.measurable_domain).inter ((measurable_id.add_const _) hΛ)
  have dU : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    exact disjoint_left.mpr fun x hi hj => hij (((p.mem_domain_iff x _).mp hi.1.2).trans
      ((p.mem_domain_iff x _).mp hj.1.2).symm)
  have dV : Pairwise (Function.onFun Disjoint V) := by
    intro i j hij
    refine disjoint_left.mpr fun y hi hj => hij ?_
    have he := p.small_inj hs hi.2 hj.2 ((p.fold_add y i).trans (p.fold_add y j).symm)
    exact (p.unique hi.1.2 hj.1.2 he).2
  have eU : p.fold ⁻¹' A ∩ Λ = ⋃ v, U v := by
    ext x
    rw [mem_iUnion]
    constructor
    · exact fun hx => ⟨p.index x,⟨hx.1,p.fold_mem x⟩,hx.2⟩
    · rintro ⟨v,hv⟩
      obtain rfl := (p.mem_domain_iff x v).mp hv.1.2
      exact ⟨hv.1.1,hv.2⟩
  have eV : A ∩ p.fold '' Λ = ⋃ v, V v := by
    ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨hy,x,hx,rfl⟩
      exact ⟨p.index x,⟨hy,p.fold_mem x⟩,by simpa [fold] using hx⟩
    · rintro ⟨v,hv⟩
      exact ⟨hv.1.1,y+p.shift v,hv.2,(p.fold_add y v).trans (p.fold_id hv.1.2)⟩
  rw [eU,eV,measure_iUnion dU mU,measure_iUnion dV mV]
  refine tsum_congr fun v => ?_
  have e : V v = (fun x => x + p.shift v) ⁻¹' U v := by
    ext x; simp [V,U]
  rw [e, measure_preimage_add_right]

lemma integral_fold {Λ : Set Plane} (hΛ : MeasurableSet Λ) (hs : p.SmallWindow Λ)
    {F G : Config → ℝ≥0∞} (mF : Measurable F) (mG : Measurable G)
    (he : ∀ {N : ℕ} {x : Fin N → Plane}, (∀ i, x i ∈ Λ) → F (cf (p.fold ∘ x)) = G (cf x)) :
    ∫⁻ S, F S ∂mQ (p.fold '' Λ) = ∫⁻ S, G S ∂mQ Λ := by
  rw [lintegral_mQ mF,lintegral_mQ mG]
  refine tsum_congr fun N => congrArg _ ?_
  have hm := measurePreserving_pi (fun _ : Fin N => volume.restrict Λ)
    (fun _ => volume.restrict (p.fold '' Λ)) (fun _ => p.preserving hΛ hs)
  unfold lI lb
  have m : Measurable fun x : Fin N → Plane => F (cf x) := mF.comp (measurable_cf _)
  rw [volume_pi,Measure.restrict_pi_pi, ← hm.lintegral_comp m,
    ← Measure.restrict_pi_pi]
  exact setLIntegral_congr_fun (measurableSet_lb _ hΛ) fun _ hx => he (mem_lb.mp hx)

end Orient.Period
