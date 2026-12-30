import Orient.Design.Jets
import Orient.Design.Plane

noncomputable section
open LJ LJ.Local Filter Topology Set
open scoped Classical
namespace Orient.Concrete

-- (8.4) crude uniform bounds for all finite sectors including subsets.
def UniformJets (η : ℝ) (V : Correction) :=
  ∃ B L : ℝ, 0 ≤ B ∧ ∀ p : Period, L ≤ p.L →
    ∀ k (x : Sector k) (σ : Fin k → Bits), (∀ i j, i ≠ j → η < sepDist p (x i) (x j)) →
      ∀ A, Jets B x 7 (fun y => sector p V σ y A)

lemma count_trees {k n : ℕ} (p : Period) (x : Sector k) (o : Fin n → Op k) :
    tree p x o ≤ (Fintype.card (Fin n → Fin n) : ℝ) := by
  have s (i j : Fin k) : 0 ≤ sepDist p (x i) (x j) := by
    exact le_ciInf fun _ => norm_nonneg _
  unfold tree
  refine le_trans (Finset.sum_le_sum (g := fun _ => (1:ℝ)) fun f _ => ?_) (by simp)
  split
  · apply Finset.prod_le_one₀
    · intro i _
      split <;> positivity
    intro i _
    split
    · exact le_rfl
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (s _ _)))
  exact zero_le_one

-- (8.4) convert a word in evaluation order into the recursive mixed operation.
def ops {k : ℕ} (l : List (Fin k × Fin 2)) : List (Op k) :=
  l.reverse.map fun x => (x.1,some x.2)

lemma jet_eq {k : ℕ} (l : List (Fin k × Fin 2)) (F : Sector k → Finset (Fin k) → ℝ)
    (x : Sector k) (A : Finset (Fin k)) :
    jet l (fun y => F y A) x = mixed (ops l) F x A := by
  induction l generalizing F x with
  | nil => rfl
  | cons o l ih =>
    obtain ⟨i,d⟩ := o
    let G := fun y A => part i d (fun z => F z A) y
    change jet l (fun y => G y A) x = _
    rw [ih G]
    have app (u : List (Op k)) (z : Sector k) (B : Finset (Fin k)) :
        mixed u G z B = mixed (u ++ [(i,some d)]) F z B := by
      induction u generalizing z B with
      | nil => rfl
      | cons a u h =>
        rcases a with ⟨a,_|b⟩ <;> simp only [List.cons_append,mixed,h]
    rw [app]
    simp [ops]

variable {η L : ℝ} {V U : Correction}

lemma uniform_jets (reg : Regular η L V)
    (bound : ∀ n : ℕ, 1 ≤ n → n ≤ 7 → ∃ b, opBound η L V n b false) :
    UniformJets η V := by
  have ex : ∀ n ∈ Finset.Icc 1 7, ∃ b, opBound η L V n b false :=
    fun n hn => bound _ (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
  choose! b hb using ex
  let cost := fun n => |b n| * (Fintype.card (Fin n → Fin n) : ℝ)
  let B := ∑ n ∈ Finset.Icc 1 7, cost n
  have pos (n : ℕ) : 0 ≤ cost n := by unfold cost; positivity
  have bp : 0 ≤ B := Finset.sum_nonneg fun n _ => pos n
  refine ⟨B,L,bp,fun p hp => ?_⟩
  have all (k : ℕ) (x : Sector k) (σ : Fin k → Bits)
      (s : ∀ i j, i ≠ j → η < sepDist p (x i) (x j)) :
      Jets B x 7 (fun y => sector p V σ y Finset.univ) := by
    apply jets_of_pure
    · exact reg.2.2 p (by intro q e; cases e; exact hp) k x σ s
    intro l hl hl'
    rw [jet_eq]
    let n := (ops l).length
    have hn : n ∈ Finset.Icc 1 7 := by simp [n,ops,hl,hl']
    let o : Fin n → Op k := (ops l).get
    have ho : allowed η p x o := by
      refine ⟨s,fun i _ _ _ => ?_⟩
      have hi : o i ∈ ops l := List.get_mem _ _
      obtain ⟨z,_,e⟩ := List.mem_map.mp hi
      rw [← e]
      simp
    have w := hb n hn p hp k x σ o ho
    have eq : List.ofFn o = ops l := List.ofFn_get _
    rw [eq] at w
    have nn : 0 ≤ tree p x o := by
      apply Finset.sum_nonneg
      intro f _
      split
      · exact Finset.prod_nonneg fun i _ => by split <;> positivity
      exact le_rfl
    exact w.trans ((mul_le_mul (le_abs_self _) (count_trees p x o) nn (abs_nonneg _)).trans
      (Finset.single_le_sum (f := cost) (fun i _ => pos i) hn))
  intro k x σ s A
  let e := fun i => (A.equivFin.symm i).val
  have inj : Function.Injective e := fun _ _ h => A.equivFin.symm.injective (Subtype.ext h)
  have a : Finset.univ.image e = A := by
    ext i
    rw [Finset.mem_image]
    exact ⟨fun ⟨v,_,h⟩ => h ▸ (A.equivFin.symm v).property,
      fun h => ⟨A.equivFin ⟨i,h⟩,Finset.mem_univ _,by simp [e]⟩⟩
  have u := (all _ (x ∘ e) (σ ∘ e) (fun i j h => s _ _ (inj.ne h))).reindex e inj bp
  have eq (y : Sector k) :
      sector p V (σ ∘ e) (y ∘ e) Finset.univ = sector p V σ y A := by
    let f := fun i => (rep p (y i),σ i)
    change V p (Finset.univ.image (f ∘ e)) = V p (A.image f)
    rw [← Finset.image_image,a]
  exact u.congr (.of_forall fun y => (eq y).symm)

lemma UniformJets.sub (v : UniformJets η V) (u : UniformJets η U) :
    UniformJets η (V-U) := by
  obtain ⟨B,L,b,h⟩ := v
  obtain ⟨C,M,c,g⟩ := u
  exact ⟨B+C,max L M,add_nonneg b c,fun p hp k x σ s A =>
    (h p (le_max_left _ _ |>.trans hp) k x σ s A).sub
      (g p (le_max_right _ _ |>.trans hp) k x σ s A)⟩

lemma line_error {k : ℕ} {x : Sector k} {f : Sector k → ℝ} {B t : ℝ} {i : Fin k} {d : Fin 2}
    (bp : 0 ≤ B) (ht : t ≠ 0)
    (h : ∀ s, |s| ≤ |t| → Jets B (line x i d s) 2 f) :
    let g := f ∘ line x i d
    |(g t-g 0)/t - deriv g 0| ≤ B*|t| := by
  intro g
  let I := Icc (-|t|) |t|
  have a (s) (hs : s ∈ I) := h s (abs_le.mpr hs)
  have d₁ (s) (hs : s ∈ I) : DifferentiableAt ℝ g s :=
    ((a s hs).1.differentiableAt one_ne_zero).comp _ (line_smooth _ _ _ _)
  have e : deriv g = part i d f ∘ line x i d := funext (line_deriv _ _)
  have d₂ (s) (hs : s ∈ I) : DifferentiableAt ℝ (deriv g) s := by
    rw [e]
    exact (((a s hs).2 i d).2.1.differentiableAt one_ne_zero).comp _ (line_smooth _ _ _ _)
  have d₃ (s) (hs : s ∈ I) : ‖deriv (deriv g) s‖ ≤ B := by
    rw [e,line_deriv,Real.norm_eq_abs]
    exact ((((a s hs).2 i d).2).2 i d).1
  have z : (0:ℝ) ∈ I := abs_le.mp (by simp)
  have s : ∃ u ∈ I, deriv g u = (g t-g 0)/t := by
    rcases lt_or_gt_of_ne ht with n|n
    · have sub : Icc t 0 ⊆ I := Icc_subset_Icc (neg_abs_le _) (abs_nonneg _)
      obtain ⟨u,hu,h'⟩ := exists_deriv_eq_slope g n
        (fun x hx => (d₁ x (sub hx)).continuousAt.continuousWithinAt)
        (fun x hx => (d₁ x (sub (Ioo_subset_Icc_self hx))).differentiableWithinAt)
      exact ⟨u,sub (Ioo_subset_Icc_self hu),by rw [h',zero_sub,div_neg,← neg_div,neg_sub]⟩
    have sub : Icc 0 t ⊆ I := Icc_subset_Icc (neg_nonpos.mpr (abs_nonneg _)) (le_abs_self _)
    obtain ⟨u,hu,h'⟩ := exists_deriv_eq_slope g n
      (fun x hx => (d₁ x (sub hx)).continuousAt.continuousWithinAt)
      (fun x hx => (d₁ x (sub (Ioo_subset_Icc_self hx))).differentiableWithinAt)
    exact ⟨u,sub (Ioo_subset_Icc_self hu),by simpa using h'⟩
  obtain ⟨u,hu,he⟩ := s
  have q := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le d₂ d₃ z hu
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,he] at q
  exact q.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hu) bp)

lemma UniformJets.taylor (h : UniformJets η V) (L : ℝ) : Run.TorusTaylor η L V := by
  obtain ⟨B,M,b,h⟩ := h
  intro k x σ A hx l hl i d
  refine ⟨2^l.length*B,?_⟩
  let y := line x i d
  have co (a : Fin k) : Continuous fun t => y t a :=
    (continuous_apply a).comp (line_smooth x i d).continuous
  have s : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a b, a ≠ b → η < ‖y t a-y t b‖ := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases e : a = b
    · exact .of_forall fun _ he => (he e).elim
    have c' : Continuous (fun t => ‖y t a-y t b‖) := ((co a).sub (co b)).norm
    exact ((c'.tendsto 0).eventually (lt_mem_nhds
      (by simpa [y] using hx a b e))).mono fun _ h _ => h
  obtain ⟨δ,hδ,g⟩ := Metric.eventually_nhds_iff.mp s
  have u : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a b, ‖y t a-y t b‖ < ‖x a-x b‖+1 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    exact (((co a).sub (co b)).norm.tendsto 0).eventually
      (gt_mem_nhds (by simp [y]))
  obtain ⟨δ',hδ',g'⟩ := Metric.eventually_nhds_iff.mp u
  have big : ∀ᶠ T : ℝ in atTop, ∀ a b, 2*(‖x a-x b‖+1) ≤ T :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_ge_atTop _
  obtain ⟨T,hT,hm,hn⟩ := (big.and ((eventually_ge_atTop M).and (eventually_ge_atTop L))).exists
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) (lt_min hδ hδ'))] with t ht ht'
  refine ⟨T,hn,fun p hp => ?_⟩
  apply line_error (x := x) (f := fun z => mixed l (sector p V σ) z A)
    (i := i) (d := d) (by positivity) ht
  intro s hs
  have st : dist s 0 ≤ dist t 0 := by simpa [Real.dist_eq]
  obtain ⟨g₁,g₂⟩ := lt_min_iff.mp (st.trans_lt (Metric.mem_ball.mp ht'))
  have sep : ∀ a b, a ≠ b → η < sepDist p (y s a) (y s b) := by
    intro a b e
    rw [lift_dist p _ _ (by linarith [hT a b,g' g₂ a b])]
    exact g g₁ a b e
  exact (jets_mixed (n := 6) (F := sector p V σ) (h p (hm.trans hp) k (y s) σ sep)
    b l (by omega) A).mono le_rfl (by omega)

end Orient.Concrete
