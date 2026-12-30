import LJLow.TreesUpper

/-!
# The number of spanning trees as a product over the sites

For a finite set `A` of sites and `y ∈ A` let `gA A y` be the effective conductance in `A` between
`y` and the set of the smaller sites (`σ_y^{-2}` in the notation of Section 14.4).  Then

* `log_tau_eq`: `log τ(A) = ∑_{y ∈ A} log (gA A y)` for connected `A` (with `log 0 = 0`);
* `gA_mono`: `gA` is increasing in `A` (Rayleigh's principle);
* `gA_le_four`, `one_le_gA`, `le_gA_of_reachable`: bounds.
-/

namespace LJ.Low

open Finset Matrix

/-! ### Hadamard's inequality -/

section hadamard

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem det_le_prod_diag {M : Matrix n n ℝ} (hM : M.PosDef) : M.det ≤ ∏ i, M i i := by
  have hd : ∀ i, 0 < M i i := fun i => hM.diag_pos
  set s : n → ℝ := fun i => (Real.sqrt (M i i))⁻¹ with hs
  have hspos : ∀ i, 0 < s i := fun i => inv_pos.mpr (Real.sqrt_pos.mpr (hd i))
  have hsq : ∀ i, s i * M i i * s i = 1 := by
    intro i
    have h1 := Real.mul_self_sqrt (hd i).le
    have h2 := (Real.sqrt_pos.mpr (hd i)).ne'
    simp only [hs]
    field_simp
    rw [sq, h1]
  set N := diagonal s * M * diagonal s with hN
  have hNapp : ∀ i j, N i j = s i * M i j * s j := by
    intro i j
    rw [hN, mul_diagonal, diagonal_mul]
  have hNpos : N.PosDef := by
    refine posDef_of ?_ fun x hx => ?_
    · ext i j
      rw [transpose_apply, hNapp, hNapp, ← congrFun (congrFun (PosDef_symm hM) i) j,
        transpose_apply]
      ring
    · have h1 : x ⬝ᵥ N *ᵥ x = (fun i => s i * x i) ⬝ᵥ M *ᵥ fun i => s i * x i := by
        simp only [dotProduct, mulVec, hNapp, mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        ring
      rw [h1]
      refine PosDef_pos hM fun h => hx ?_
      ext i
      have := congrFun h i
      simp only [Pi.zero_apply, mul_eq_zero, (hspos i).ne', false_or] at this
      exact this
  have h2 := log_det_le_trace hNpos
  have h3 : N.trace = Fintype.card n := by
    simp only [Matrix.trace, diag_apply, hNapp, hsq, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [h3, sub_self] at h2
  have h4 : N.det ≤ 1 := by
    have := (Real.log_nonpos_iff hNpos.det_pos.le).mp h2
    exact this
  have h5 : N.det = (∏ i, s i) * M.det * ∏ i, s i := by
    rw [hN, det_mul, det_mul, det_diagonal]
  have h6 : (∏ i, s i) * (∏ i, M i i) * ∏ i, s i = 1 := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_eq_one fun i _ => hsq i
  have h7 : 0 < ∏ i, s i := prod_pos fun i _ => hspos i
  rw [h5, ← h6] at h4
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_right h4 h7) h7

end hadamard

/-- Upper bound for a determinant by the values of the quadratic form. -/
theorem det_le_prod {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (c : Fin n → Fin n → ℝ) (h1 : ∀ i, c i i = 1) (h2 : ∀ i j, i < j → c i j = 0) :
    S.det ≤ ∏ i, c i ⬝ᵥ S *ᵥ c i := by
  set B : Matrix (Fin n) (Fin n) ℝ := fun i j => c i j with hB
  have hdet : B.det = 1 := by
    rw [det_of_isLowerTriangular (M := B) fun i j hij => h2 i j hij]
    exact prod_eq_one fun i _ => h1 i
  have hdiag : ∀ i, (B * S * Bᵀ) i i = c i ⬝ᵥ S *ᵥ c i := by
    intro i
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    rfl
  have hpos : (B * S * Bᵀ).PosDef := by
    refine posDef_of ?_ fun x hx => ?_
    · rw [transpose_mul, transpose_mul, transpose_transpose, PosDef_symm hS, Matrix.mul_assoc]
    · have h3 : x ⬝ᵥ (B * S * Bᵀ) *ᵥ x = (Bᵀ *ᵥ x) ⬝ᵥ S *ᵥ (Bᵀ *ᵥ x) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      rw [h3]
      refine PosDef_pos hS fun h => hx ?_
      refine Matrix.eq_zero_of_mulVec_eq_zero (M := Bᵀ) ?_ h
      rw [det_transpose, hdet]
      exact one_ne_zero
  have h4 := det_le_prod_diag hpos
  rw [det_mul, det_mul, det_transpose, hdet, one_mul, mul_one] at h4
  simpa only [hdiag] using h4

/-- Infima of products. -/
lemma le_prod_sInf {ι : Type*} (s : Finset ι) (T : ι → Set ℝ) (h0 : ∀ i ∈ s, ∀ a ∈ T i, 0 ≤ a)
    (hne : ∀ i ∈ s, (T i).Nonempty) {D : ℝ} (h : ∀ a : ι → ℝ, (∀ i ∈ s, a i ∈ T i) → D ≤ ∏ i ∈ s, a i) :
    D ≤ ∏ i ∈ s, sInf (T i) := by
  classical
  have h1 : Filter.Tendsto (fun ε : ℝ => ∏ i ∈ s, (sInf (T i) + ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∏ i ∈ s, sInf (T i))) := by
    have h2 : Continuous fun ε : ℝ => ∏ i ∈ s, (sInf (T i) + ε) := by fun_prop
    have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h3
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h2 : ∀ i ∈ s, ∃ a ∈ T i, a < sInf (T i) + ε := fun i hi =>
    exists_lt_of_csInf_lt (hne i hi) (lt_add_of_pos_right _ hε)
  choose! a ha ha' using h2
  exact (h a ha).trans (prod_le_prod₀ (fun i hi => h0 i hi _ (ha i hi)) fun i hi => (ha' i hi).le)

/-! ### Energies -/

open Classical in
/-- The Dirichlet energy in `A`. -/
noncomputable def en (A : Finset Site) (f : Site → ℝ) : ℝ :=
  (∑ x ∈ A, ∑ y ∈ A, if Nbr x y then (f x - f y) ^ 2 else 0) / 2

lemma en_nonneg (A : Finset Site) (f : Site → ℝ) : 0 ≤ en A f := by
  refine div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ => ?_) (by norm_num)
  split_ifs <;> positivity

lemma en_mono {A B : Finset Site} (h : A ⊆ B) (f : Site → ℝ) : en A f ≤ en B f := by
  have h0 : ∀ x y : Site, (0 : ℝ) ≤ @ite _ (Nbr x y) (Classical.propDecidable _) ((f x - f y) ^ 2) 0 := by
    intro x y; split_ifs <;> positivity
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine (sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg h fun y _ _ => h0 x y).trans ?_
  exact sum_le_sum_of_subset_of_nonneg h fun x _ _ => sum_nonneg fun y _ => h0 x y

lemma sq_le_en {A : Finset Site} (f : Site → ℝ) {x y : Site} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : Nbr x y) : (f x - f y) ^ 2 ≤ en A f := by
  classical
  have hne : (x, y) ≠ (y, x) := by
    intro h
    have : x = y := congrArg Prod.fst h
    exact not_nbr_self x (this ▸ hxy)
  rw [en, ← sum_product', le_div_iff₀ (by norm_num)]
  have h1 : ({(x, y), (y, x)} : Finset (Site × Site)) ⊆ A ×ˢ A := by
    intro p hp
    rw [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact mem_product.mpr ⟨hx, hy⟩
    · exact mem_product.mpr ⟨hy, hx⟩
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg h1 fun p _ _ => ?_)
  · rw [sum_pair hne, ite_eq_left hxy, ite_eq_left hxy.symm]
    ring
  · split_ifs <;> positivity

/-- The admissible functions. -/
def admF (y : Site) : Set (Site → ℝ) := {f | f y = 1 ∧ ∀ y', SLt y' y → f y' = 0}

/-- The conductance between `y` and the smaller sites. -/
noncomputable def gA (A : Finset Site) (y : Site) : ℝ := sInf (en A '' admF y)

lemma SLt.asymm {x y : Site} (h : SLt x y) : ¬ SLt y x := by
  unfold SLt at *; omega

lemma SLt_trichotomy (x y : Site) : SLt x y ∨ x = y ∨ SLt y x := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only [SLt, Prod.mk.injEq]
  omega

open Classical in
lemma single_mem_admF (y : Site) : (fun z => if z = y then (1 : ℝ) else 0) ∈ admF y :=
  ⟨by simp, fun y' h => by simp [h.ne]⟩

lemma admF_nonempty (A : Finset Site) (y : Site) : (en A '' admF y).Nonempty :=
  ⟨_, Set.mem_image_of_mem _ (single_mem_admF y)⟩

lemma admF_bdd (A : Finset Site) (y : Site) : BddBelow (en A '' admF y) :=
  ⟨0, by rintro _ ⟨f, _, rfl⟩; exact en_nonneg A f⟩

lemma gA_le {A : Finset Site} {y : Site} {f : Site → ℝ} (hf : f ∈ admF y) : gA A y ≤ en A f :=
  csInf_le (admF_bdd A y) (Set.mem_image_of_mem _ hf)

lemma le_gA {A : Finset Site} {y : Site} {c : ℝ} (h : ∀ f ∈ admF y, c ≤ en A f) : c ≤ gA A y :=
  le_csInf (admF_nonempty A y) (by rintro _ ⟨f, hf, rfl⟩; exact h f hf)

lemma gA_nonneg (A : Finset Site) (y : Site) : 0 ≤ gA A y := le_gA fun f _ => en_nonneg A f

/-- Rayleigh's principle. -/
lemma gA_mono {A B : Finset Site} (h : A ⊆ B) (y : Site) : gA A y ≤ gA B y :=
  le_gA fun f hf => (gA_le hf).trans (en_mono h f)

lemma gA_le_four (A : Finset Site) (y : Site) : gA A y ≤ 4 := by
  classical
  refine (gA_le (single_mem_admF y)).trans ?_
  rw [en, div_le_iff₀ (by norm_num)]
  set f : Site → ℝ := fun z => if z = y then (1 : ℝ) else 0 with hf
  have h1 : ∀ x ∈ A, ∀ z ∈ A, (if Nbr x z then (f x - f z) ^ 2 else 0) ≤
      (if x = y then (if Nbr y z then (1 : ℝ) else 0) else 0) +
        if z = y then (if Nbr y x then (1 : ℝ) else 0) else 0 := by
    intro x _ z _
    by_cases hxz : Nbr x z
    · rw [ite_eq_left hxz]
      by_cases h1 : x = y
      · subst h1
        have h2 : z ≠ x := fun h => not_nbr_self x (h ▸ hxz)
        simp [hf, h2, hxz]
      · by_cases h2 : z = y
        · subst h2
          simp [hf, h1, hxz.symm]
        · simp [hf, h1, h2]
    · rw [ite_eq_right hxz]
      split_ifs <;> norm_num
  have h2 : ∑ z ∈ A, (if Nbr y z then (1 : ℝ) else 0) ≤ 4 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have h3 : (A.filter fun z => Nbr y z).card ≤ dirs.card := by
      refine card_le_card_of_injOn (fun z => z - y) ?_ fun a _ b _ h => sub_left_injective h
      intro z hz
      obtain ⟨d, hd, rfl⟩ := nbr_iff_dir.mp (mem_filter.mp hz).2
      simpa [mem_dirs] using hd
    have h4 : dirs.card = 4 := by decide
    rw [h4] at h3
    exact_mod_cast h3
  calc _ ≤ ∑ x ∈ A, ∑ z ∈ A, ((if x = y then (if Nbr y z then (1 : ℝ) else 0) else 0) +
        if z = y then (if Nbr y x then (1 : ℝ) else 0) else 0) :=
        sum_le_sum fun x hx => sum_le_sum fun z hz => h1 x hx z hz
    _ = (∑ x ∈ A, if x = y then (∑ z ∈ A, if Nbr y z then (1 : ℝ) else 0) else 0) +
          ∑ z ∈ A, if z = y then (∑ x ∈ A, if Nbr y x then (1 : ℝ) else 0) else 0 := by
        simp_rw [sum_add_distrib]
        congr 1
        · refine sum_congr rfl fun x _ => ?_
          split_ifs <;> simp
        · rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          split_ifs <;> simp
    _ ≤ 4 + 4 := by
        refine add_le_add ?_ ?_ <;>
        · rw [sum_ite_eq']
          split_ifs
          · exact h2
          · norm_num
    _ = 4 * 2 := by norm_num

/-- If a smaller neighbour of `y` belongs to `A`. -/
lemma one_le_gA {A : Finset Site} {y y' : Site} (hy : y ∈ A) (hy' : y' ∈ A) (h : SLt y' y)
    (hn : Nbr y y') : 1 ≤ gA A y := by
  refine le_gA fun f hf => ?_
  have := sq_le_en f hy hy' hn
  rwa [hf.1, hf.2 y' h, sub_zero, one_pow] at this

/-- Differences along a path. -/
lemma abs_sub_le_walk {A : Finset Site} (f : Site → ℝ) {x y : Site}
    (p : (gr (A : Set Site)).Walk x y) : |f x - f y| ≤ p.length * Real.sqrt (en A f) := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    have h1 : |f u - f v| ≤ Real.sqrt (en A f) :=
      Real.abs_le_sqrt (sq_le_en f h.1 h.2.1 h.2.2)
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    calc |f u - f w| ≤ |f u - f v| + |f v - f w| := abs_sub_le _ _ _
      _ ≤ _ := by linarith

lemma walk_support_subset {A : Finset Site} {x y : Site} (hx : x ∈ A)
    (p : (gr (A : Set Site)).Walk x y) : ∀ z ∈ p.support, z ∈ A := by
  induction p with
  | nil => intro z hz; rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hx
  | @cons u v w h p ih =>
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hx
    · exact ih h.2.1 z hz

/-- If `y` is joined to a smaller site. -/
lemma le_gA_of_reachable {A : Finset Site} {y y' : Site} (hy : y ∈ A) (h : SLt y' y)
    (hr : (gr (A : Set Site)).Reachable y y') : 1 / (A.card : ℝ) ^ 2 ≤ gA A y := by
  classical
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have h1 : p.length ≤ A.card := by
    have h2 : p.support.toFinset ⊆ A := fun z hz =>
      walk_support_subset hy p z (List.mem_toFinset.mp hz)
    have h3 := card_le_card h2
    rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support] at h3
    omega
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr ⟨y, hy⟩
  refine le_gA fun f hf => ?_
  have h2 := abs_sub_le_walk f p
  rw [hf.1, hf.2 y' h, sub_zero, abs_one] at h2
  have h3 : 1 ≤ (A.card : ℝ) * Real.sqrt (en A f) :=
    h2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (Real.sqrt_nonneg _))
  rw [div_le_iff₀ (by positivity)]
  calc (1 : ℝ) = 1 ^ 2 := by norm_num
    _ ≤ ((A.card : ℝ) * Real.sqrt (en A f)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, Real.sq_sqrt (en_nonneg _ _)]; ring

/-- The smallest site. -/
lemma gA_min {A : Finset Site} {y : Site} (h : ∀ z ∈ A, ¬ SLt z y) : gA A y = 0 := by
  classical
  refine le_antisymm ?_ (gA_nonneg _ _)
  have hf : (fun z => if SLt z y then (0 : ℝ) else 1) ∈ admF y :=
    ⟨ite_eq_right fun h : SLt y y => h.ne rfl, fun y' h => ite_eq_left h⟩
  refine (gA_le hf).trans (le_of_eq ?_)
  rw [en, sum_eq_zero, zero_div]
  intro x hx
  refine sum_eq_zero fun z hz => ?_
  simp [h x hx, h z hz]

/-! ### The product formula -/

section prodformula

variable {m : ℕ} {x : Fin (m + 1) → Site}

open Classical in
lemma lapO_quad {A : Finset Site} (hinj : Function.Injective x) (hA : ∀ y, y ∈ A ↔ ∃ i, x i = y)
    (f : Site → ℝ) : (f ∘ x) ⬝ᵥ lapO (enumG x) 0 *ᵥ (f ∘ x) = en A f + f (x 0) ^ 2 := by
  have h1 : A = univ.image x := by
    ext y; rw [hA y]; simp
  rw [lapO, add_mulVec, dotProduct_add]
  congr 1
  · have h2 := lap_quad (x := x) (f ∘ x)
    refine Eq.trans ?_ (h2.trans ?_)
    · congr!
    · rw [en, h1, sum_image hinj.injOn]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [sum_image hinj.injOn]
      rfl
  · simp only [dotProduct, mulVec_diagonal, Function.comp_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    ring

theorem tau_eq_prod {A : Finset Site} (hne : A.Nonempty) (hA : PConn (A : Set Site)) :
    ∃ o ∈ A, (∀ y ∈ A, y ≠ o → SLt o y) ∧
      (tau (gr (A : Set Site)) : ℝ) = ∏ y ∈ A.erase o, gA A y := by
  classical
  obtain ⟨m, x, hm, hx, hxA⟩ := exists_enum A hne
  have hinj := enum_injective hx
  have hconn := enumG_connected hxA hA hinj
  have hdet := det_lapO hconn (0 : Fin (m + 1))
  rw [enumG_tau hinj hxA] at hdet
  set S := (lapO (enumG x) 0).submatrix Fin.rev Fin.rev with hS
  have hSpos : S.PosDef := (lapO_posDef hconn 0).submatrix Fin.rev_injective
  have hSdet : S.det = tau (gr (A : Set Site)) := by
    rw [← hdet, hS]
    exact det_submatrix_equiv_self Fin.revPerm _
  have hquad : ∀ f : Site → ℝ, (fun i => f (x (Fin.rev i))) ⬝ᵥ S *ᵥ (fun i => f (x (Fin.rev i))) =
      en A f + f (x 0) ^ 2 := by
    intro f
    rw [← lapO_quad hinj hxA f]
    have h1 : S *ᵥ (fun i => f (x (Fin.rev i))) = ((lapO (enumG x) 0) *ᵥ (f ∘ x)) ∘ Fin.revPerm := by
      have := submatrix_mulVec_equiv (lapO (enumG x) 0) (fun i => f (x (Fin.rev i)))
        (Fin.rev : Fin (m + 1) → Fin (m + 1)) Fin.revPerm
      refine Eq.trans ?_ (this.trans ?_)
      · rfl
      · have h2 : ((fun i => f (x (Fin.rev i))) ∘ (Fin.revPerm.symm : Fin (m + 1) → Fin (m + 1))) =
            f ∘ x := by
          funext i; simp
        rw [h2]; rfl
    rw [h1]
    exact Equiv.sum_comp Fin.revPerm fun i => (f ∘ x) i * ((lapO (enumG x) 0) *ᵥ (f ∘ x)) i
  have hmin : ∀ i, i ≠ 0 → SLt (x 0) (x i) := fun i hi => hx 0 i (Fin.pos_of_ne_zero hi)
  have hx0 : x 0 ∈ A := (hxA _).mpr ⟨0, rfl⟩
  refine ⟨x 0, hx0, ?_, ?_⟩
  · intro y hy hne
    obtain ⟨i, rfl⟩ := (hxA y).mp hy
    exact hmin i fun h => hne (by rw [h])
  -- the product over the sites as a product over the indices
  have hprod : ∏ y ∈ A.erase (x 0), gA A y =
      ∏ i : Fin (m + 1), if Fin.rev i = 0 then 1 else gA A (x (Fin.rev i)) := by
    have h0 := Equiv.prod_comp Fin.revPerm fun i => if i = 0 then (1 : ℝ) else gA A (x i)
    simp only [Fin.revPerm_apply] at h0
    rw [h0]
    have h1 : A.erase (x 0) = (univ.erase (0 : Fin (m + 1))).image x := by
      ext y
      simp only [mem_erase, hxA, mem_image, mem_univ, and_true]
      constructor
      · rintro ⟨h, i, rfl⟩
        exact ⟨i, fun hi => h (by rw [hi]), rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨fun h => hi (hinj h), i, rfl⟩
    rw [h1, prod_image hinj.injOn, ← mul_prod_erase univ _ (mem_univ (0 : Fin (m + 1)))]
    simp only [ite_true, one_mul]
    exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_erase.mp hi).1]
  rw [hprod, ← hSdet]
  refine le_antisymm ?_ ?_
  · -- upper bound for the determinant
    have h1 : ∀ i : Fin (m + 1), (if Fin.rev i = 0 then (1 : ℝ) else gA A (x (Fin.rev i))) =
        sInf (if Fin.rev i = 0 then {1} else en A '' admF (x (Fin.rev i))) := by
      intro i
      split_ifs
      · rw [csInf_singleton]
      · rfl
    rw [prod_congr rfl fun i _ => h1 i]
    refine le_prod_sInf _ _ ?_ ?_ fun a ha => ?_
    · intro i _ a ha
      split_ifs at ha
      · rw [Set.mem_singleton_iff.mp ha]; exact zero_le_one
      · obtain ⟨f, _, rfl⟩ := ha; exact en_nonneg _ _
    · intro i _
      split_ifs
      · exact Set.singleton_nonempty _
      · exact admF_nonempty _ _
    · have h2 : ∀ i, ∃ f : Site → ℝ, f (x (Fin.rev i)) = 1 ∧
          (∀ j, i < j → f (x (Fin.rev j)) = 0) ∧ en A f + f (x 0) ^ 2 = a i := by
        intro i
        have hai := ha i (mem_univ i)
        split_ifs at hai with hi
        · refine ⟨fun _ => 1, rfl, fun j hj => ?_, ?_⟩
          · exfalso
            have h3 : i = Fin.last m := by
              rw [← Fin.rev_rev i, hi, Fin.rev_zero]
            exact absurd hj (not_lt.mpr (h3 ▸ Fin.le_last j))
          · rw [Set.mem_singleton_iff.mp hai]
            simp [en]
        · obtain ⟨f, hf, hfa⟩ := hai
          refine ⟨f, hf.1, fun j hj => hf.2 _ (hx _ _ (Fin.rev_lt_rev.mpr hj)), ?_⟩
          rw [hf.2 (x 0) (hmin _ hi), hfa]; ring
      choose f hf1 hf2 hf3 using h2
      have h3 := det_le_prod hSpos (fun i j => f i (x (Fin.rev j))) hf1 hf2
      refine h3.trans (le_of_eq (prod_congr rfl fun i _ => ?_))
      rw [hquad (f i), hf3]
  · -- lower bound
    refine prod_le_det (m + 1) S _ hSpos (fun i => ?_) fun i c hc hc0 => ?_
    · split_ifs
      · exact zero_le_one
      · exact gA_nonneg _ _
    · let f : Site → ℝ := fun y => if h : ∃ j, x (Fin.rev j) = y then c h.choose else 0
      have hf : ∀ j, f (x (Fin.rev j)) = c j := by
        intro j
        have h : ∃ j', x (Fin.rev j') = x (Fin.rev j) := ⟨j, rfl⟩
        have h1 : f (x (Fin.rev j)) = c h.choose := dite_eq_left h
        rw [h1, Fin.rev_injective (hinj h.choose_spec)]
      have hcf : c = fun j => f (x (Fin.rev j)) := funext fun j => (hf j).symm
      rw [hcf, hquad f]
      split_ifs with hi
      · have h1 : f (x 0) = 1 := by rw [← hi, hf, hc]
        rw [h1]
        linarith [en_nonneg A f]
      · refine le_add_of_le_of_nonneg (gA_le ⟨by rw [hf, hc], fun y' hy' => ?_⟩) (sq_nonneg _)
        by_cases h : ∃ j, x (Fin.rev j) = y'
        · obtain ⟨j, rfl⟩ := h
          rw [hf]
          refine hc0 j ?_
          by_contra hij
          rcases (not_lt.mp hij).lt_or_eq with h1 | h1
          · exact hy'.asymm (hx _ _ (Fin.rev_lt_rev.mpr h1))
          · exact hy'.ne (by rw [h1])
        · exact dite_eq_right h

end prodformula

/-- **The product formula.** -/
theorem log_tau_eq {A : Finset Site} (hne : A.Nonempty) (hA : PConn (A : Set Site)) :
    Real.log (tau (gr (A : Set Site))) = ∑ y ∈ A, Real.log (gA A y) := by
  classical
  obtain ⟨o, ho, hmin, h⟩ := tau_eq_prod hne hA
  have hpos : ∀ y ∈ A.erase o, gA A y ≠ 0 := by
    intro y hy
    obtain ⟨h1, h2⟩ := mem_erase.mp hy
    have h3 := le_gA_of_reachable h2 (hmin y h2 h1) (hA y h2 o ho)
    have h4 : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hne
    have h5 : 0 < 1 / (A.card : ℝ) ^ 2 := by positivity
    exact (h5.trans_le h3).ne'
  have h0 : gA A o = 0 := gA_min fun z hz hzo => by
    by_cases hzo' : z = o
    · exact hzo.ne hzo'
    · exact (hmin z hz hzo').asymm hzo
  rw [h, Real.log_prod hpos, ← add_sum_erase A _ ho, h0, Real.log_zero, zero_add]

end LJ.Low
