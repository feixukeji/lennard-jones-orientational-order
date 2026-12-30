import Orient.Design.Walls

/-! §6. The reference measure counts colour words before forgetting labels.
The pointwise comparisons below need no measurability of the selections. -/
noncomputable section
open LJ LJ.Local MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Swap

def Coloured (k : ℕ) (A : Cloud) := ∀ x ∈ A, ∀ i ∈ x.2, i < k

lemma mass_mono {k : ℕ} {B : Set Plane} {f g : Cloud → ℝ≥0∞}
    (h : ∀ A, Coloured k A → f A ≤ g A) :
    integrate k B f ≤ integrate k B g := by
  refine ENNReal.tsum_le_tsum fun n => mul_le_mul_right (lintegral_mono fun x =>
    Finset.sum_le_sum fun σ _ => h _ ?_) _
  intro u hu i hi
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hi
  exact b.isLt

lemma mass_scale {c : ℝ≥0∞} (hc : c ≠ ⊤) (k : ℕ) (B : Set Plane) (f : Cloud → ℝ≥0∞) :
    integrate k B (fun A => c * f A) = c * integrate k B f := by
  unfold integrate
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [← Finset.mul_sum,lintegral_const_mul' c _ hc,mul_left_comm c]

lemma mass_one (k : ℕ) {B : Set Plane} (hB : volume B ≠ ⊤) :
    integrate k B (fun _ => 1) =
      ENNReal.ofReal (Real.exp ((2:ℝ)^k * (volume B).toReal)) := by
  let v := (2:ℝ)^k * (volume B).toReal
  have h : Real.exp v = ∑' n : ℕ, v^n / n.factorial := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  change _ = ENNReal.ofReal (Real.exp v)
  rw [h,ENNReal.ofReal_tsum_of_nonneg (fun _ => by unfold v; positivity)
    (Real.summable_pow_div_factorial v)]
  refine tsum_congr fun n => ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,nsmul_eq_mul,mul_one,lintegral_const,Measure.restrict_apply_univ,
    volume_pi_pi,Finset.prod_const]
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by unfold v; positivity),
    ENNReal.ofReal_natCast,div_eq_mul_inv,mul_comm _ ((n.factorial : ℝ≥0∞)⁻¹)]
  simp [v,ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2^k),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_pow,ENNReal.ofReal_toReal hB,mul_pow]

lemma mass_bounded {k : ℕ} {B : Set Plane} (hB : volume B ≠ ⊤)
    {f : Cloud → ℝ≥0∞} {c : ℝ} (h : ∀ A, Coloured k A → f A ≤ ENNReal.ofReal c) :
    integrate k B f ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (mass_mono (B := B)
    (g := fun _ => ENNReal.ofReal c * 1) (fun A ha => by simpa using h A ha))
  rw [mass_scale ENNReal.ofReal_ne_top k B (fun _ => 1),mass_one _ hB]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

lemma step_range (t : ℝ) : step01 t ∈ Icc (0:ℝ) 1 := by
  have hn (u : ℝ) : 0 ≤ stepFn u := by unfold stepFn; split <;> positivity
  have hp : 0 < stepFn t + stepFn (1-t) := by
    unfold stepFn
    split_ifs <;> first | positivity | linarith
  exact ⟨div_nonneg (hn _) hp.le,(div_le_one hp).mpr (le_add_of_nonneg_right (hn _))⟩

lemma step_zero {t : ℝ} (h : t ≤ 0) : step01 t = 0 := by
  simp [step01,stepFn,not_lt.mpr h]

lemma step_one {t : ℝ} (h : 1 ≤ t) : step01 t = 1 := by
  simp [step01,stepFn,show 0 < t by linarith,show ¬ 0 < 1-t by linarith]

lemma prod_range {α : Type} {s : Finset α} {f : α → ℝ}
    (h : ∀ i ∈ s, f i ∈ Icc (0:ℝ) 1) :
    ∏ i ∈ s, f i ∈ Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg fun i hi => (h i hi).1,
   Finset.prod_le_one₀ (fun i hi => (h i hi).1) fun i hi => (h i hi).2⟩

lemma mul_range {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    x*y ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

lemma hard_range (η : ℝ) (p : Period) (X : Cloud) : hardFactor η p X ∈ Icc (0:ℝ) 1 :=
  ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr
    (prod_range (fun _ _ => prod_range (fun _ _ => step_range _))).2⟩

lemma hard_zero {η : ℝ} (hη : 0 < η) {p : Period} {X : Cloud}
    (h : ¬ separated p η X) : hardFactor η p X = 0 := by
  unfold separated at h
  push Not at h
  obtain ⟨x,hx,y,hy,ne,e⟩ := h
  unfold hardFactor
  rw [Finset.prod_eq_zero hx (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ne.symm,hy⟩)
    (step_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) hη.le))),Real.sqrt_zero]

open Concrete
variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {ν : Channel}

lemma bits_range (j : ℕ) (p : Period) (X Y : Cloud) :
    (run a U).bits j p X Y ∈ Icc (0:ℝ) 1 := by
  refine prod_range fun x _ => prod_range fun k _ => ?_
  have g : (run a U).gate p X x.1 k ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have s : (run a U).survival p X x.1 k ∈ Icc (0:ℝ) 1 := survive _
  have h := mul_range g (show 1-(run a U).survival p X x.1 k ∈ Icc (0:ℝ) 1 from
    ⟨sub_nonneg.mpr s.2,sub_le_self _ s.1⟩)
  unfold Run.bit
  split
  · exact h
  exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩

lemma cross_range (r : Run) (p : Period) (C A : Cloud) :
    r.crossFactor p C A ∈ Icc (0:ℝ) 1 :=
  mul_range (hard_range _ _ _) (prod_range fun _ _ => prod_range fun _ _ => step_range _)

lemma gamma_range (j : ℕ) (p : Period) (ν : Channel) (A : Cloud) :
    let r := run a U
    r.gamma j p ν A ∈ Icc 0 (Real.exp (r.chem j p (ν.2.1 ∪ A) - r.chem j p ν.2.1)) := by
  intro r
  simp only [Run.gamma]
  split
  · rw [mul_assoc]
    have h := mul_range (cross_range r p ν.2.1 A)
      (bits_range (a := a) (U := U) j p (ν.2.1 ∪ A) (A ∪ r.retained j p ν))
    exact ⟨mul_nonneg (Real.exp_pos _).le h.1,mul_le_of_le_one_right (Real.exp_pos _).le h.2⟩
  exact ⟨le_rfl,(Real.exp_pos _).le⟩

lemma prelim_nonneg (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period) (z : Plane) (X : Cloud) :
    0 ≤ prelim a l j p z X :=
  Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => le_max_left _ _

lemma old_nonneg (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period) (ν : Channel) (A : Cloud) :
    0 ≤ old a l j p ν A :=
  div_nonneg (le_max_left _ _) (add_nonneg zero_le_one (prelim_nonneg ..))

lemma completion {l : ℕ → ℝ} {A : Cloud} {o : Bool} (h : 0 < weight a l j p ν A o) :
    Nonempty (completions a j p ν A o) := by
  by_contra! e
  simp [weight] at h

lemma old_completion {l : ℕ → ℝ} {A : Cloud} (h : 0 < old a l j p ν A) :
    Nonempty (completions a j p ν A true) := by
  apply completion (l := l)
  by_contra! e
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg e
    (add_nonneg zero_le_one (prelim_nonneg a l j p ν.1 (ν.2.1 ∪ A))))) h

lemma finite_labels (a : Params) (j : ℕ) (C : Cloud) : Finite (labels a j C) := by
  let I := Concrete.box (5*a.R j+a.R j/2)
  let S := insert (0 : Plane) (C.image Prod.fst)
  have mem {i : Lattice} (hi : i ∈ band a j) : i ∈ I := by
    simp only [I,Concrete.box,Finset.mem_product,Finset.mem_Icc]
    have := hi.2
    unfold rad at this
    omega
  have val (f : labels a j C) (i) : f.val i ∈ S := by
    by_cases hi : i ∈ band a j
    · obtain ⟨x,hx,eq⟩ := f.property.2.1 i hi
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x,hx,eq.symm⟩)
    rw [f.property.2.2 i hi]
    exact Finset.mem_insert_self _ _
  apply Finite.of_injective (fun (f : labels a j C) (i : I) => (⟨_,val f i.val⟩ : S))
  intro f g h
  refine Subtype.ext (funext fun i => ?_)
  by_cases hi : i ∈ band a j
  · exact congrArg Subtype.val (congrFun h ⟨i,mem hi⟩)
  rw [f.property.2.2 i hi,g.property.2.2 i hi]

lemma old_le_one {l : ℕ → ℝ} {A : Cloud}
    (hc : ∀ x ∈ ν.2.1, ∀ i ∈ x.2, i ≤ a.topBit j)
    (ha : Coloured (a.topBit j+1) A) : old a l j p ν A ≤ 1 := by
  by_cases hp : 0 < old a l j p ν A
  · obtain ⟨X,hX⟩ := old_completion hp
    let C := ν.2.1
    have d : Disjoint C A := hX.2.1
    have f : ν.2.2 ∈ labels a j C := hX.2.2.1
    have col : ∀ x ∈ C ∪ A, ∀ i ∈ x.2, i ≤ a.topBit j := by
      intro x hx i hi
      rcases Finset.mem_union.mp hx with h|h
      · exact hc x h i hi
      exact Nat.le_of_lt_succ (ha x h i hi)
    obtain ⟨hn,eq⟩ := normal a l j p ν.1 (C ∪ A) col
    have one := (div_le_one (by linarith : 0 < 1+prelim a l j p ν.1 (C ∪ A))).mpr
      (le_add_of_nonneg_left zero_le_one)
    rw [← eq] at one
    have hA : A ∈ (C ∪ A).powerset := Finset.mem_powerset.mpr Finset.subset_union_right
    have e := (Finset.single_le_sum (f := fun B => ∑' g : labels a j ((C ∪ A) \ B),
      old a l j p (ν.1,(C ∪ A) \ B,g) B) (fun _ _ => tsum_nonneg fun _ => old_nonneg ..) hA).trans one
    rw [Finset.union_sdiff_cancel_right d] at e
    have := finite_labels a j C
    let _ := Fintype.ofFinite (labels a j C)
    rw [tsum_fintype] at e
    exact (Finset.single_le_sum (f := fun g : labels a j C => old a l j p (ν.1,C,g) A)
      (fun _ _ => old_nonneg ..) (Finset.mem_univ ⟨_,f⟩)).trans e
  exact (not_lt.mp hp).trans zero_le_one

lemma integral_mono {r : Run} {f g : Cloud → ℝ}
    (hn : ∀ A, 0 ≤ r.gamma j p ν A)
    (h : ∀ A, Coloured (r.a.topBit j+1) A → f A ≤ g A) :
    r.integralAt j p ν f ≤ r.integralAt j p ν g := by
  unfold Run.integralAt
  exact mass_mono fun A hA => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h A hA) (hn A))
      (Real.exp_pos _).le)

theorem compare (h : (run a U).ChannelOK j p ν) :
    let r := run a U
    r.Zo j p ν ≤ r.Zop j p ν ∧ r.Zip j p ν ≤ r.Zn j p ν := by
  intro r
  have nonneg (A) : 0 ≤ r.gamma j p ν A := (gamma_range ..).1
  constructor
  · unfold Run.Zo Run.Zop
    refine integral_mono nonneg fun A hA => ?_
    split
    · exact old_le_one (a := a) (l := r.spacing) (p := p) (j := j) (ν := ν)
        (fun x hx => (h.2.2.1 x hx).2) hA
    exact not_lt.mp (by assumption)
  unfold Run.Zip Run.Zn
  refine integral_mono nonneg fun A _ => ?_
  split
  · exact le_of_eq (Eq.symm (by assumption))
  exact le_max_left _ _

end Orient.Swap
