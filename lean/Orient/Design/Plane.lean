import Orient.Design.Evolution

/-! §8.3. The volume comparison is only for first operations. Telescope it
to obtain convergence of values, then use difference quotients on the tori.
This argument does not take an eighth derivative or assume convergence of
any of the mixed derivatives. -/
noncomputable section
open Set Filter Topology LJ LJ.Local
open scoped Classical
namespace Orient.Concrete

lemma large_period (L : ℝ) : ∀ᶠ n in atTop, L ≤ (exhaustion n).L := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop L)] with n hn
  exact le_trans hn (le_add_of_nonneg_right zero_le_one)

lemma lift_dist (p : Period) (x y : Plane) (h : 2*‖x-y‖ ≤ p.L) :
    sepDist p x y = ‖x-y‖ := by
  unfold sepDist
  have z : p.shift 0 = 0 := by
    rw [Period.shift,show triPoint p.L 0 = 0 by ext i; fin_cases i <;> simp [triPoint],map_zero]
  have l (v : Lattice) : ‖x-y‖ ≤ ‖x-y+p.shift v‖ := by
    by_cases hv : v = 0
    · simp [hv,z]
    have b : p.L ≤ ‖p.shift v‖ := by
      rw [Period.shift,LinearIsometryEquiv.norm_map]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [norm_triPoint_sq]
      exact le_mul_of_one_le_right (sq_nonneg _) (one_le_hexNat ⟨v,hv⟩)
    have w := norm_sub_le (x-y+p.shift v) (x-y)
    rw [add_sub_cancel_left] at w
    linarith
  refine le_antisymm ?_ (le_ciInf l)
  exact (ciInf_le (show BddBelow (range fun v => ‖x-y+p.shift v‖) from
    ⟨_,forall_mem_range.mpr l⟩) 0).trans (by simp [z])

lemma tree_limit {k m : ℕ} {x : Fin k → Plane} {o : Fin m → Op k} {η : ℝ}
    (h : allowed η none x o) :
    ∀ᶠ n in atTop, allowed η (exhaustion n) x o ∧ tree (exhaustion n) x o = tree none x o := by
  have g : ∀ᶠ n in atTop, ∀ i j, sepDist (exhaustion n) (x i) (x j) = sepDist none (x i) (x j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (large_period _).mono fun n hn => lift_dist _ _ _ hn
  filter_upwards [g] with n hn
  refine ⟨⟨fun i j e => by rw [hn]; exact h.1 i j e,h.2⟩,?_⟩
  simp only [tree,hn]

-- After (8.4): value convergence on each subset of a separated labelled configuration.
def Values (η : ℝ) (V : Correction) :=
  ∀ k (x : Fin k → Plane) (σ : Fin k → Bits), (∀ i j, i ≠ j → η < ‖x i-x j‖) →
    ∀ A, Tendsto (fun n => sector (exhaustion n) V σ x A) atTop (𝓝 (sector none V σ x A))

lemma insertion_limit {η L b : ℝ} {V : Correction} (vol : volBound η L V b)
    {k : ℕ} (x : Fin k → Plane) (σ : Fin k → Bits) (sep : ∀ i j, i ≠ j → η < ‖x i-x j‖)
    (i : Fin k) :
    let f := fun p => mixed [(i,none)] (sector p V σ) x Finset.univ
    Tendsto (fun n => f (exhaustion n)) atTop (𝓝 (f none)) := by
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  have g₀ : Tendsto (fun r : ℝ => 1+r-‖x i-0‖) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _ tendsto_id)
  have g : Tendsto (fun r : ℝ => b/(1+r-‖x i-0‖)^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp g₀)
  have h : ∀ᶠ r : ℝ in atTop, ∀ j, x j ∈ Metric.closedBall (0:Plane) r :=
    eventually_all.mpr fun j => by simp only [Metric.mem_closedBall]; exact eventually_ge_atTop _
  obtain ⟨r,hr,he⟩ := (h.and (g.eventually (gt_mem_nhds hε))).exists
  filter_upwards [large_period L,large_period (8*r)] with n hn hn'
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (vol _ hn 0 r hn' k x σ (i,none) hr sep) he

lemma values {η L b : ℝ} {V : Correction} (reg : Regular η L V) (vol : volBound η L V b) :
    Values η V := by
  intro k x σ sep A
  induction A using Finset.induction_on with
  | empty =>
    simp only [sector,Finset.image_empty,reg.1]
    exact tendsto_const_nhds
  | @insert i A hi ih =>
    let S := insert i A
    let e := S.equivFin.symm
    let y := fun j => x (e j)
    let τ := fun j => σ (e j)
    let j := e.symm ⟨i,Finset.mem_insert_self _ _⟩
    have g := insertion_limit vol y τ
      (fun a b h => sep _ _ (fun eq => h (e.injective (Subtype.ext eq)))) j
    have eq (p : Option Period) :
        mixed [(j,none)] (sector p V τ) y Finset.univ =
          sector p V σ x S - sector p V σ x A := by
      let F := fun i => (rep p (x i),σ i)
      let u := fun a => (e a).val
      have ej : u j = i := by simp [u,j]
      have a : Finset.univ.image u = S := by
        ext w
        rw [Finset.mem_image]
        exact ⟨fun ⟨v,_,h⟩ => h ▸ (e v).property,
          fun h => ⟨e.symm ⟨w,h⟩,Finset.mem_univ _,by simp [u]⟩⟩
      have d : (Finset.univ.erase j).image u = A := by
        rw [Finset.image_erase (show Function.Injective u from
          fun a b h => e.injective (Subtype.ext h)),a,ej]
        exact Finset.erase_insert hi
      change V p (Finset.univ.image (F ∘ u)) - V p ((Finset.univ.erase j).image (F ∘ u)) =
        V p (S.image F) - V p (A.image F)
      rw [← Finset.image_image,← Finset.image_image,a,d]
    simp only [eq] at g
    simpa only [sub_add_cancel] using g.add ih

lemma values_sub {η : ℝ} {V U : Correction} (f : Values η V) (g : Values η U) :
    Values η (V-U) := fun k x σ h A => (f k x σ h A).sub (g k x σ h A)

-- A triangular array of secants with an eventual uniform Taylor error.
lemma derivative_limit (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), Tendsto (fun n => f n t) atTop (𝓝 (g t)))
    (C : ℝ) (w : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᶠ n in atTop,
      |(f n t - f n 0)/t - deriv (f n) 0| ≤ C*|t|) :
    Tendsto (fun n => deriv (f n) 0) atTop (𝓝 (deriv g 0)) := by
  let d := fun n => deriv (f n) 0
  let a := fun t => (g t-g 0)/t
  have small (ε : ℝ) (he : 0 < ε) : ∀ᶠ t in 𝓝[≠] (0:ℝ),
      ∀ᶠ n in atTop, dist (a t) (d n) < ε := by
    have c : Continuous (fun t : ℝ => C*|t|) := by fun_prop
    have u : ∀ᶠ t in 𝓝 (0:ℝ), C*|t| < ε/2 :=
      c.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos he))
    filter_upwards [w,u.filter_mono nhdsWithin_le_nhds,h.filter_mono nhdsWithin_le_nhds]
      with t wt ut ht
    have l := (ht.sub h.self_of_nhds).div_const t
    filter_upwards [wt,Metric.tendsto_nhds.mp l _ (half_pos he)] with n wn hn
    rw [Real.dist_eq] at hn ⊢
    unfold a d
    exact (abs_sub_le _ ((f n t-f n 0)/t) _).trans_lt (by rw [abs_sub_comm]; linarith)
  have cd : CauchySeq d := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨t,ht⟩ := (small _ (half_pos he)).exists
    obtain ⟨N,hN⟩ := eventually_atTop.mp ht
    exact ⟨N,fun i hi j hj => (dist_triangle_left _ _ (a t)).trans_lt
      (by linarith [hN i hi,hN j hj])⟩
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete cd
  have hd : HasDerivAt g b 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero,Metric.tendsto_nhds]
    intro ε he
    filter_upwards [small _ (half_pos he)] with t ht
    have l : dist (a t) b ≤ ε/2 :=
      le_of_tendsto (tendsto_const_nhds.dist hb) (ht.mono fun _ e => e.le)
    simpa [a,smul_eq_mul,div_eq_inv_mul] using l.trans_lt (half_lt_self he)
  rw [hd.deriv]
  exact hb

lemma mixed_limit {η L : ℝ} {V : Correction} (v : Values η V) (h : Run.TorusTaylor η L V)
    {k : ℕ} (x : Fin k → Plane) (σ : Fin k → Bits) (sep : ∀ i j, i ≠ j → η < ‖x i-x j‖)
    (l : List (Op k)) (hl : l.length ≤ 6) (A : Finset (Fin k)) :
    Tendsto (fun n => mixed l (sector (exhaustion n) V σ) x A) atTop
      (𝓝 (mixed l (sector none V σ) x A)) := by
  induction l generalizing x A with
  | nil => exact v k x σ sep A
  | cons o l ih =>
    have le : l.length ≤ 5 := by simp at hl; omega
    rcases o with ⟨i,_|d⟩
    · exact (ih x sep (by omega) A).sub (ih x sep (by omega) (A.erase i))
    let y := fun t : ℝ => Function.update x i (x i+t • EuclideanSpace.single d (1:ℝ))
    have u (i' : Fin k) : Continuous fun t => y t i' := by
      by_cases e : i' = i
      · simp only [y,e,Function.update_self]; fun_prop
      simp only [y,Function.update_of_ne e]; exact continuous_const
    have s : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a b, a ≠ b → η < ‖y t a-y t b‖ := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
      by_cases e : a = b
      · exact .of_forall fun _ he => (he e).elim
      have u' := ((u a).sub (u b)).norm.continuousAt (x := 0)
      exact (u'.eventually (lt_mem_nhds (show η < ‖y 0 a-y 0 b‖ by
        simpa [y] using sep a b e))).mono fun _ h _ => h
    obtain ⟨C,w⟩ := h k x σ A sep l le i d
    refine derivative_limit (fun n t => mixed l (sector (exhaustion n) V σ) (y t) A)
      (fun t => mixed l (sector none V σ) (y t) A)
      (s.mono fun t ht => ih _ ht (by omega) A) C ?_
    filter_upwards [w] with t ht
    obtain ⟨T,_,e⟩ := ht
    exact (large_period T).mono fun n hn => e _ hn

end Orient.Concrete
