import Orient.PerLim.Lift

/-! Exact variation of the energy, including the self-images. -/
noncomputable section
open MeasureTheory Set LJ LJ.Local LJ.Exp
open scoped ENNReal
namespace Orient.Period
variable (p : Period) {m n : ℝ}

def interaction (m n : ℝ) (S T : Config) :=
  ∑' a : p.central S, wx m n (p.lift T) a.val

lemma energy_eq (hn : 2 < n) (hm : n < m) (S : Config) :
    p.energy m n S = 1/2 * p.interaction m n S S := by
  unfold energy interaction
  congr 1
  refine tsum_congr fun x => ?_
  unfold Exp.wx
  rw [← (p.latticeEquiv S).tsum_eq]
  let f := fun a : p.central S × (ℤ × ℤ) =>
    Gen.V m n ‖x.val - (a.1.val + p.shift a.2)‖
  have h : Function.support f ⊆ {a | a ≠ (x,0)} := by
    rintro a ha rfl
    exact ha (by simp [f, Exp.V_zero hn hm])
  simp only [dist_eq_norm]
  exact tsum_subtype_eq_of_support_subset h

lemma measurable_weight (hn : 2 < n) (hm : n < m) (β μ : ℝ) :
    Measurable (p.weight m n β μ) := by
  have h1 : Measurable fun S => p.interaction m n S S :=
    measurable_tsum_conf p.measurable_base (g := fun S x => wx m n (p.lift S) x)
      ((measurable_wx2 m n).comp ((p.measurable_lift.comp measurable_fst).prodMk measurable_snd))
  have h2 : Measurable fun S => ((p.central S).ncard : ℝ) := by
    have h := ((Measure.measurable_coe MeasurableSet.univ).comp
      (Config.measurable_meas.comp p.measurable_base)).ennreal_toReal
    simpa only [Function.comp_apply,p.all_count, ENNReal.toReal_natCast] using h
  unfold weight
  simp_rw [p.energy_eq hn hm]
  exact (((h2.const_mul μ).sub (h1.const_mul _)).const_mul β).exp

lemma periodic_wx (S : Config) (m n : ℝ) (x : Plane) :
    wx m n (p.lift S) (p.fold x) = wx m n (p.lift S) x := by
  let T := p.lift S
  let a := p.shift (p.index x)
  have e (y : Plane) : y + a ∈ T.val ↔ y ∈ T.val := by
    unfold T a
    rw [p.mem_lift,p.fold_add,p.mem_lift]
  let E : T.val ≃ T.val := Equiv.ofBijective (fun y => ⟨y.val+a,(e _).mpr y.property⟩)
    ⟨fun _ _ h => Subtype.ext (add_right_cancel (congrArg Subtype.val h)),fun y =>
      ⟨⟨y.val-a,(e _).mp (by rw [sub_add_cancel]; exact y.property)⟩,Subtype.ext (sub_add_cancel _ _)⟩⟩
  unfold Exp.wx
  conv_rhs => rw [← E.tsum_eq]
  refine tsum_congr fun y => ?_
  change Gen.V m n (dist (x-a) y.val) = Gen.V m n (dist x (y.val+a))
  rw [dist_eq_norm,dist_eq_norm,sub_add_eq_sub_sub_swap]

private lemma field_series (hp : 4 < p.L) (hn : 2 < n) (hm : n < m) (S : Config) (x : Plane) :
    wx m n (p.lift S) x =
      ∑' y : p.central S, ∑' v, Gen.V m n (dist x (y.val + p.shift v)) := by
  have h := (Exp.summable_iff hn hm _ x).mpr (p.lift_nb hp S hn x)
  have h' := h.comp_injective (p.latticeEquiv S).injective
  unfold Exp.wx
  rw [← (p.latticeEquiv S).tsum_eq]
  exact h'.tsum_prod

lemma interaction_comm (hp : 4 < p.L) (hn : 2 < n) (hm : n < m) (S T : Config) :
    p.interaction m n S T = p.interaction m n T S := by
  let _ := (p.central_finite S).fintype
  let _ := (p.central_finite T).fintype
  unfold interaction
  simp_rw [p.field_series hp hn hm]
  simp only [tsum_fintype (β := p.central S),tsum_fintype (β := p.central T)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
  refine tsum_congr fun v => ?_
  change Gen.V m n (dist x.val (y.val + p.shift (-v))) = _
  rw [p.shift_neg,dist_comm y.val,dist_eq_norm,dist_eq_norm,
    show x.val - (y.val + -p.shift v) = x.val + p.shift v - y.val by abel]

lemma central_join (S T : Config) :
    p.central (jn S T) = p.central T ∪ p.central S := union_inter_distrib_right _ _ _

lemma interaction_join (m n : ℝ) {S T : Config} (hd : Disjoint (p.central T) (p.central S))
    (U : Config) :
    p.interaction m n (jn S T) U = p.interaction m n T U + p.interaction m n S U := by
  have := (p.central_finite S).to_subtype
  have := (p.central_finite T).to_subtype
  unfold interaction
  rw [p.central_join]
  exact Summable.tsum_union_disjoint (f := wx m n (p.lift U)) hd Summable.of_finite Summable.of_finite

lemma interaction_cf {N : ℕ} {x : Fin N → Plane} (hi : Function.Injective (p.fold ∘ x))
    (m n : ℝ) (T : Config) :
    p.interaction m n (cf (p.fold ∘ x)) T = ∑ i, wx m n (p.lift T) (x i) := by
  have hc : p.central (cf (p.fold ∘ x)) = (cf (p.fold ∘ x)).val :=
    inter_eq_left.mpr (range_subset_iff.mpr fun _ => p.fold_mem _)
  unfold interaction
  rw [hc,tsum_cf hi]
  exact Finset.sum_congr rfl fun _ _ => p.periodic_wx _ _ _ _

lemma interaction_out (hp : 4 < p.L) (hn : 2 < n) (hm : n < m)
    {N : ℕ} {x : Fin N → Plane} (hi : Function.Injective x) {T : Config} {Λ : Set Plane}
    (hx : ∀ i, x i ∈ Λ) (hT : (p.lift T).inn Λ = cf x) :
    (∑ i, wx m n (p.lift T) (x i)) =
      (∑ i, wx m n ((p.lift T).out Λ) (x i)) + 2 * Gen.energy m n x := by
  let ξ := (p.lift T).out Λ
  have he : jn ξ (cf x) = p.lift T := by
    rw [← hT]
    apply Config.ext'
    change ((p.lift T).inn Λ).val ∪ ((p.lift T).val \ Λ) = _
    rw [Config.inn_carrier]
    exact inter_union_sdiff _ _
  have e (a) : wx m n (p.lift T) a = wx m n ξ a + ∑ i, Gen.V m n (dist a (x i)) := by
    have hξ : nb n ξ a ≠ ⊤ := ne_top_of_le_ne_top (p.lift_nb hp T hn a)
      (nb_mono n sdiff_subset a)
    exact he ▸ (wx_jn hn hm hξ hi (fun i h => h.2 (hx i)))
  simp_rw [e, Finset.sum_add_distrib]
  congr 1
  rw [← Gen.sum_offdiag_eq_two_energy]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split
  · subst j; rw [dist_self,Exp.V_zero hn hm]
  · rfl

def action (m n μ : ℝ) (S : Config) :=
  p.energy m n S - μ * (p.central S).ncard

lemma action_empty (m n μ : ℝ) : p.action m n μ emp = 0 := by
  simp [action,energy,central,emp]

lemma action_add (hp : 4 < p.L) (hn : 2 < n) (hm : n < m) (μ : ℝ)
    {N : ℕ} {x : Fin N → Plane} (hi : Function.Injective x)
    (hfi : Function.Injective (p.fold ∘ x)) {Λ : Set Plane} (hx : ∀ i, x i ∈ Λ)
    {S : Config} (hd : Disjoint (p.lift S).val Λ)
    (hT : (p.lift (jn S (cf (p.fold ∘ x)))).inn Λ = cf x) :
    let T := jn S (cf (p.fold ∘ x))
    p.action m n μ T = p.action m n μ S +
      (ham m n μ (p.lift S) x + ham m n μ ((p.lift T).out Λ) x) / 2 := by
  let X := cf (p.fold ∘ x)
  have h : Disjoint (p.central X) (p.central S) := by
    rw [disjoint_left]
    rintro _ ⟨⟨i,rfl⟩,_⟩ hs
    exact disjoint_left.mp hd ((p.mem_lift S (x i)).mpr hs.1) (hx i)
  have hc : (p.central (jn S X)).ncard = N + (p.central S).ncard := by
    rw [p.central_join,ncard_union_eq h (p.central_finite X) (p.central_finite S),
      p.cf_count hfi (fun _ => p.fold_mem _)]
  change p.action m n μ (jn S X) = _
  unfold action Exp.ham
  rw [hc,Nat.cast_add,p.energy_eq hn hm,p.energy_eq hn hm,p.interaction_join m n h,
    p.interaction_comm hp hn hm S (jn S X), p.interaction_join m n h,
    p.interaction_cf hfi,p.interaction_cf hfi,p.interaction_out hp hn hm hi hx hT]
  ring

end Orient.Period
