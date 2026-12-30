import Orient.Rec.Period

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Concrete.Code

variable {r : Run} {γ : ℝ} {j : ℕ} {p : Period} {X : Cloud}

lemma key_injective : Function.Injective key := by
  intro x y h
  have e : (x 0,x 1) = (y 0,y 1) := congrArg ofLex h
  exact plane_ext (congrArg Prod.fst e) (congrArg Prod.snd e)

lemma order_image {α : Type} [LinearOrder α] (s : Finset α) {n : ℕ} (h : s.card = n) :
    Finset.univ.image (s.orderEmbOfFin h) = s := by
  refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr
    fun i _ => s.orderEmbOfFin_mem h i) ?_
  rw [Finset.card_image_of_injective _ (s.orderEmbOfFin h).injective]
  simp [h]

lemma pins (p : Period) (M : ℕ) (K : Finset Plane) :
    Finset.univ.image (pin p M K) = K := by
  let f := fun x => toLex (toLex (Record.cellIndex p (2^Nat.clog 2 M) x),key x)
  let g := fun z : Lex (Lex (ℤ × ℤ) × Lex (ℝ × ℝ)) =>
    !₂[(ofLex (ofLex z).2).1,(ofLex (ofLex z).2).2]
  have inv : Function.LeftInverse g f := by
    intro x
    apply plane_ext <;> rfl
  have hc := Finset.card_image_of_injective K inv.injective
  have e : pin p M K = g ∘ ((K.image f).orderEmbOfFin hc) := by
    funext i
    unfold pin
    dsimp only
    rw [dite_eq_left hc]
    rfl
  rw [e,← Finset.image_image,order_image,Finset.image_image,inv.id,Finset.image_id]

lemma spacing_pos (hx : r.admissible j p X) : 0 < r.spacing j := by
  by_contra! h
  have g := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (r.a.M j)) h
  exact p.pos.not_ge (hx.1.trans_le g)

lemma top_le {a : Params} (i : ℕ) : a.topBit i ≤ Nat.log 2 (a.M i) := by
  apply Nat.log_mono_right
  refine le_trans ?_ (show a.R i ≤ a.M i by unfold Params.M; omega)
  by_cases h : a.R i = 0
  · simp [h,Real.zero_rpow (by norm_num : (3/4:ℝ) ≠ 0)]
  have g : (1:ℝ) ≤ a.R i := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
  have t := Real.rpow_le_rpow_of_exponent_le g (by norm_num : (3/4:ℝ) ≤ 1)
  rw [Real.rpow_one] at t
  simpa using Nat.floor_mono t

lemma selected_mem {x : Plane} {k : ℕ} (h : (x,k) ∈ selections r j p X) :
    ∃ y ∈ X, y.1 = x ∧ (k ≤ r.a.topBit j → k ∈ y.2) := by
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
  obtain ⟨y,hy,e⟩ := Finset.mem_image.mp hi
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨m,g⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hy).1
  exact ⟨y,m,rfl,fun h => by simpa only [ite_eq_left h] using g⟩

lemma selected_fixed {a : Plane × ℕ} (h : a ∈ selections r j p X) :
    a.1 ∈ fixed r j p X :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst h)

lemma fixed_subset : fixed r j p X ⊆ X.image Prod.fst := by
  intro x hx
  rcases Finset.mem_union.mp hx with h|h
  · obtain ⟨⟨y,k⟩,hy,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨z,hz,e,_⟩ := selected_mem hy
    exact Finset.mem_image.mpr ⟨z,hz,e⟩
  exact (Finset.mem_filter.mp h).1

lemma fixed_domain (hx : r.admissible j p X) {x} (h : x ∈ fixed r j p X) :
    x ∈ p.domain := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (fixed_subset h)
  exact (hx.2.2.2.1 y hy).1

lemma bit_choice {k : ℕ} (hk : k ≤ r.a.topBit j) (x : Plane × Bits) (hx : x ∈ X)
    (hb : k ∈ x.2) :
    let idx := Record.cellIndex p (r.a.M j / 2^k)
    ∃! y, (y,k) ∈ selections r j p X ∧ idx x.1 = idx y := by
  intro idx
  let A := X.filter fun y => k ∈ y.2
  have ha : x ∈ A := Finset.mem_filter.mpr ⟨hx,hb⟩
  let B := A.filter fun y => idx x.1 = idx y.1
  obtain ⟨y,hy,hm⟩ := B.exists_min_image (fun z => key z.1)
    ⟨x,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨ya,ye⟩ := Finset.mem_filter.mp hy
  refine ⟨y.1,⟨?_,ye⟩,?_⟩
  · apply Finset.mem_biUnion.mpr
    refine ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le (hk.trans (top_le j))),?_⟩
    simp only [ite_eq_left hk]
    exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨ya,fun z hz e =>
      hm z (Finset.mem_filter.mpr ⟨hz,ye.trans e⟩)⟩,rfl⟩
  rintro z ⟨hz,ez⟩
  obtain ⟨l,_,hl⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨w,hw,e⟩ := Finset.mem_image.mp hl
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  simp only [ite_eq_left hk] at hw
  obtain ⟨wa,wm⟩ := Finset.mem_filter.mp hw
  exact key_injective (le_antisymm (wm y ya (ez.symm.trans ye))
    (hm w (Finset.mem_filter.mpr ⟨wa,ez⟩)))

lemma selections_ok (hx : r.admissible j p X) :
    Selections r j p X (encode r γ j p X) := by
  refine ⟨?_,?_,fun _ hk => bit_choice hk⟩
  · intro x h hbad y hy dist
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem Prod.fst hy,x.1,?_,?_⟩)
    · exact Finset.mem_image_of_mem Prod.fst (Finset.mem_filter.mpr ⟨h,hbad⟩)
    rw [p.sep_symm]
    exact dist.trans (mul_le_mul_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α := ℝ) r.a.buffer]) (spacing_pos hx).le)
  rintro ⟨x,k⟩ h
  obtain ⟨y,m,e,t⟩ := selected_mem h
  exact ⟨selected_fixed h,fun hk => ⟨y,m,e,t hk⟩⟩

lemma fixed_nonempty (hx : r.admissible j p X) : (fixed r j p X).Nonempty := by
  obtain ⟨x,h,hb|hb⟩ := hx.2.1
  · obtain ⟨k,hk⟩ := Finset.nonempty_iff_ne_empty.mpr hb
    obtain ⟨y,⟨hy,_⟩,_⟩ := bit_choice (p := p) ((hx.2.2.2.1 x h).2 k hk) x h hk
    exact ⟨_,selected_fixed hy⟩
  exact ⟨x.1,(selections_ok (γ := 1) hx).1 x h hb x h (by
    rw [p.sep_self]; exact mul_nonneg (by positivity) (spacing_pos hx).le)⟩

lemma encode_fixed (hx : r.admissible j p X) :
    let b := encode r γ j p X
    1 ≤ b.fixed ∧ b.fixed = b.K.card ∧ b.K = Finset.univ.image (fun i => p.wrap (b.pin i)) ∧
      (∀ i, b.pin i ∈ p.domain) := by
  let K := fixed r j p X
  let M := r.a.M j
  have h (i : Fin K.card) : pin p M K i ∈ p.domain := by
    apply fixed_domain hx
    have hi := Finset.mem_image_of_mem (pin p M K) (Finset.mem_univ i)
    rw [pins] at hi
    exact hi
  refine ⟨Finset.card_pos.mpr (fixed_nonempty hx),rfl,?_,h⟩
  change K = Finset.univ.image (fun i => p.wrap (pin p M K i))
  simp only [fun i => p.wrap_eq (h i),pins]

end Orient.Concrete.Code
