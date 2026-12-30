import Order.SmallAlphabet

/-! Count the initial part of the actual enumerative alphabet, including
when the samples that minimize the charge are different from the ones
that specified the signatures. -/
noncomputable section
open LJ Set Filter MeasureTheory
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {B : Book} {j n : ℕ} {p : Period} {X : Cloud} {γ : ℝ}

def affordable (r : Run) (B : Book) (γ : ℝ) (j : ℕ) (p : Period) (n : ℕ) (X : Cloud) :=
  r.admissible j p X ∧ ∃ Q, OnPiece B r γ j p (encode r γ j p X) Q ∧
    bill r γ j p X (encode r γ j p X) Q ≤ n

private lemma base_arith {q w d : ℝ} {k n : ℕ} (hq : 0 ≤ q) (hd : 0 ≤ d)
    (b : (1+q)*(1+(k:ℝ))+w+d ≤ n) : 1+(k:ℝ)+w ≤ n := by
  linarith [mul_nonneg hq (Nat.cast_nonneg (α := ℝ) k)]

private lemma base_record (r : Run) (j : ℕ) (p : Period) (X : Cloud) (b : Record)
    {Q : Measure b.Space} (h : bill r γ j p X b Q ≤ n) (g : 0 < γ) (u : γ < 1) :
    1 + (b.occupied p (r.a.M j):ℝ) + b.W (failed p (r.spacing j) (r.a.tol j) X) ≤ n := by
  have d : 0 ≤ deviation p (r.spacing j) r.a.analytic (b.placed p (∫ x, x ∂Q)) :=
    Finset.sum_nonneg fun _ _ => by split <;> positivity
  exact base_arith (Real.log_nonneg ((one_le_div g).mpr u.le)) d h

set_option maxHeartbeats 2000000 in
lemma affordable.base (h : affordable r B γ j p n X) (g : 0 < γ) (u : γ < 1) :
    1 + ((encode r 1 j p X).occupied p (r.a.M j):ℝ) + W r j p X ≤ n := by
  obtain ⟨_,Q,_,b⟩ := h
  have t := base_record r j p X (encode r γ j p X) b g u
  have ow : (encode r γ j p X).occupied p (r.a.M j) =
      (encode r 1 j p X).occupied p (r.a.M j) := by
    unfold Record.occupied
    exact congrArg (fun K : Finset Plane =>
      ∑ i ∈ Finset.range (Nat.clog 2 (r.a.M j)+1), (K.image (Record.cellIndex p (2^i))).card)
      (show (encode r γ j p X).K = (encode r 1 j p X).K from rfl)
  have ew : (encode r γ j p X).W (failed p (r.spacing j) (r.a.tol j) X) =
      W r j p X := by
    unfold W Record.W
    exact congrArg (fun S : Finset (Plane × ℕ) =>
      (failed p (r.spacing j) (r.a.tol j) X:ℝ) + ∑ a ∈ S, (1+Real.log (2^a.2)))
      (show (encode r γ j p X).selected = (encode r 1 j p X).selected from rfl)
  rwa [ow,ew] at t

private lemma representatives (eq : B.encode = encode r) (T : Finset ℕ)
    (h : ∀ m ∈ T, alphabet r γ j p n m) :
    ∃ A : Finset Cloud, T = A.image (signature r γ j p) ∧
      InjOn (signature r γ j p) ↑A ∧ ∀ X ∈ A, affordable r B γ j p n X := by
  have a (i : T) : ∃ X, signature r γ j p X = i.val ∧ affordable r B γ j p n X := by
    obtain ⟨X,hx,e,t⟩ := attained eq (h _ i.property)
    exact ⟨X,e,hx,t⟩
  choose f hf using a
  refine ⟨Finset.univ.image f,?_,?_,?_⟩
  · rw [Finset.image_image]
    ext m
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply,
      show ∀ i, signature r γ j p (f i) = i.val from fun i => (hf i).1]
    exact ⟨fun h => ⟨⟨m,h⟩,rfl⟩,fun ⟨i,e⟩ => e ▸ i.property⟩
  · intro X hx Y hy e
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg f (Subtype.ext ((hf i).1.symm.trans (e.trans (hf k).1)))
  intro X hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact (hf i).2

private lemma transversal {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (f : α → β) :
    ∃ T ⊆ A, InjOn f ↑T ∧ (A.image f).card = T.card := by
  let S := A.image f
  choose g hg using fun i : S => Finset.mem_image.mp i.property
  have left (i : S) : f (g i) = i.val := (hg i).2
  have inj : Function.Injective g :=
    fun i k e => Subtype.ext ((left i).symm.trans ((congrArg f e).trans (left k)))
  refine ⟨Finset.univ.image g,Finset.image_subset_iff.mpr (fun i _ => (hg i).1),?_,?_⟩
  · intro x hx y hy e
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg g (Subtype.ext ((left i).symm.trans (e.trans (left k))))
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe]

private lemma large_class {α β : Type} [DecidableEq β] (A : Finset α)
    (a : A.Nonempty) (f : α → β) :
    ∃ U ⊆ A, (∀ x ∈ U, ∀ y ∈ U, f x = f y) ∧ A.card ≤ (A.image f).card * U.card := by
  let S := A.image f
  let F := fun i => A.filter (fun x => f x = i)
  obtain ⟨i,_,mx⟩ := S.exists_max_image (fun i => (F i).card) (a.image _)
  refine ⟨F i,Finset.filter_subset _ _,fun x hx y hy =>
    (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm,?_⟩
  have h := Finset.sum_fiberwise_of_maps_to (s := A) (t := S) (g := f)
    (fun x hx => Finset.mem_image_of_mem _ hx) (fun _ => (1:ℕ))
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at h
  rw [← h]
  simpa only [Finset.sum_const,smul_eq_mul] using Finset.sum_le_sum mx

/-- Either the number of signatures already fits in the layout budget,
or a single layout of occupied regular leaves accounts for the excess.
In the latter case only the identifications and fine gradient bins differ. -/
theorem alphabet_partition : Uniform D fun r B => ∀ j, r.Spaced j →
    ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ p n, ∀ T : Finset ℕ,
      (∀ m ∈ T, alphabet r γ j p n m) →
      let K := (2:ℝ)^⌊r.a.geometryBound/64*n⌋₊
      T.card ≤ K ∨ ∃ U : Finset Cloud, (∀ X ∈ U, affordable r B γ j p n X ∧
        (occupied r j p X).Nonempty ∧ signature r γ j p X ∈ T) ∧
        (∀ X ∈ U, ∀ Y ∈ U, outline r j p X = outline r j p Y) ∧
        InjOn (extraData r γ j p) ↑U ∧ (T.card:ℝ) ≤ K*U.card := by
  intro w
  filter_upwards [count_layout w,atlas_ok w] with a count ok
  intro ha hv hc V hV j sp γ g u p n T h K
  let r := run a V
  let B := book a V
  have eq : B.encode = encode r := rfl
  obtain ⟨A,e,inj,m⟩ := representatives eq T h
  have card : T.card = A.card := e ▸ Finset.card_image_iff.mpr inj
  by_cases le : (T.card:ℝ) ≤ K
  · exact .inl le
  have pk : 0 < K := by unfold K; positivity
  have ne : A.Nonempty := Finset.card_pos.mp (by
    rw [← card]; exact_mod_cast pk.trans (lt_of_not_ge le))
  obtain ⟨S,s,si,c⟩ := transversal A (outline r j p)
  have slots : ((A.image (outline r j p)).card:ℝ) ≤ K := by
    rw [c]
    exact count ha hv hc V hV j sp p n S
      (fun X hx => ⟨(m X (s hx)).1,(m X (s hx)).base g u⟩) si
  obtain ⟨U,sub,common,upper⟩ := large_class A ne (outline r j p)
  have bound : (T.card:ℝ) ≤ K*U.card := by
    rw [card]
    exact le_trans (by exact_mod_cast upper) (mul_le_mul_of_nonneg_right slots (by positivity))
  refine Or.inr ⟨U,?_,common,?_,bound⟩
  · intro X hx
    refine ⟨m X (sub hx),?_,by rw [e]; exact Finset.mem_image_of_mem _ (sub hx)⟩
    by_contra h₀
    have empty := Finset.not_nonempty_iff_eq_empty.mp h₀
    have one : U.card ≤ 1 := Finset.card_le_one.mpr (by
      have same (Y) (hy : Y ∈ U) : X = Y := by
        have x := (m X (sub hx)).1
        have y := (m Y (sub hy)).1
        exact inj (sub hx) (sub hy) (small_signature x y (ok hv r rfl _ _ _ x)
          (ok hv r rfl _ _ _ y) empty (common _ hx _ hy))
      exact fun _ hy _ hz => (same _ hy).symm.trans (same _ hz))
    exact le (bound.trans (mul_le_of_le_one_right pk.le (by exact_mod_cast one)))
  intro X hx Y hy t
  exact inj (sub hx) (sub hy) (signature_of_data (common _ hx _ hy) t)

theorem small_alphabet : Uniform D fun r _ => ∀ j, r.Spaced j →
    ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ p n, ∀ T : Finset ℕ,
      (∀ m ∈ T, alphabet r γ j p n m ∧
        ∃ X, signature r γ j p X = m ∧ occupied r j p X = ∅) →
      (T.card:ℝ) ≤ 2^⌊r.a.geometryBound/64*n⌋₊ := by
  intro w
  filter_upwards [alphabet_partition w] with a part
  intro ha hv hc V hV j sp γ g u p n T h
  rcases part ha hv hc V hV j sp γ g u p n T (fun m hm => (h m hm).1) with le|⟨U,m,_,_,b⟩
  · exact le
  rcases U.eq_empty_or_nonempty with e|⟨X,hx⟩
  · rw [e,Finset.card_empty,Nat.cast_zero,mul_zero] at b
    exact b.trans (by positivity)
  obtain ⟨_,o,t⟩ := m _ hx
  obtain ⟨Y,f,z⟩ := (h _ t).2
  rw [(Labelled.mismatch_eq f).1] at z
  exact (o.ne_empty z).elim

end Orient.Rec.Fibre
