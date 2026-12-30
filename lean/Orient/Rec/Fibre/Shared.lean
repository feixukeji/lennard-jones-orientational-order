import Orient.Rec.Fibre.Affine

noncomputable section
open LJ LJ.Local Set MeasureTheory Filter
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {γ : ℝ} {j k : ℕ} {p : Period} {X Y : Cloud} {b : Record}
  {z : b.Space} {x : Plane} {B : Book}

lemma moved_fixed (d : Discrete r j B γ p X b) (v : r.a.Valid) (hx : r.admissible j p X)
    (m : x ∈ b.K) (z : b.Space) : moved p b z x = x := by
  have ct : (b.placed p b.lift).card = b.fixed+b.free := by
    rw [d.placed,d.card]
    exact Finset.card_image_of_injOn fun _ ha _ hc e =>
      fst_inj v.2.2.1 hx.2.2.2.2 ha hc (Prod.mk.inj e).1
  rw [d.pins] at m
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
  rw [p.wrap_eq (d.domain i)]
  simpa [Record.copies,Record.pos] using moved_copy ct z (.inl i,0)

lemma moves (d : Discrete r j B γ p X b) (v : r.a.Valid) (hx : r.admissible j p X)
    (h : b.rel p r.a.ε b.lift z) :
    MapsTo (moved p b z) (support p X) (support p (b.placed p z)) ∧
    ∀ a ∈ support p X, ∀ c ∈ support p X,
      ‖(moved p b z a-moved p b z c)-(a-c)‖ ≤ r.a.ε*‖a-c‖ := by
  have ct : (b.placed p b.lift).card = b.fixed+b.free := by
    rw [d.placed,d.card]
    exact Finset.card_image_of_injOn fun _ ha _ hc e =>
      fst_inj v.2.2.1 hx.2.2.2.2 ha hc (Prod.mk.inj e).1
  rw [← same_support d.placed,← Record.range_copies,← Record.range_copies]
  constructor
  · rintro _ ⟨i,rfl⟩
    exact ⟨i,(moved_copy ct z i).symm⟩
  rintro _ ⟨a,rfl⟩ _ ⟨c,rfl⟩
  rw [moved_copy ct,moved_copy ct]
  exact Record.rel_copies h a c

lemma observed_frame (R : Ready r j) (hx : r.admissible j p X) (m : (x,k) ∈ selections r j p X) :
    Frame (support p X) (spacingAt r j k) (2^k) (observed r j p X x k) := by
  have d := R.frozen hx k
  obtain ⟨a,e,_⟩ := selected_data R hx m
  exact frame_of_factor d.positive d.tau d.small a e.ne'

lemma first_len {s : ℕ} {ℓ : ℝ} {S : Set Plane} {P : Patch} (hl : 0 < ℓ)
    (m : Frame S ℓ s P) : ‖P (1,0)-P 0‖ ≤ 2*ℓ :=
  (m.distance hl _ (in_ball.mpr (by change 1 ≤ 4*s+1; omega))).trans
    (by rw [show hex (1,0) = 1 by decide,Nat.cast_one,mul_one])

set_option maxHeartbeats 800000 in
theorem shared_chart (L : Linked r γ j p X Y b z) (R : Ready r j)
    (d : Discrete r j B γ p X b) (pl : b.placed p z = Y.image fun u => (u.1,∅))
    (rel : b.rel p r.a.ε b.lift z) (m : (x,k) ∈ selections r j p X)
    (n : (x,k) ∈ selections r j p Y) :
    ∀ i ∈ ball (4*2^k+1), moved p b z (observed r j p X x k i) = observed r j p Y x k i := by
  let P := observed r j p X x k
  let T := moved p b z
  let V := observed r j p Y x k
  let l := spacingAt r j k
  have a := L.pair
  have fr := R.frozen a.left k
  have hl : 0 < l := fr.positive
  obtain ⟨u,_,_,w⟩ := selected_data R a.left m
  obtain ⟨v,_⟩ := selected_data R a.right n
  have A : Frame (support p X) l (2^k) P := observed_frame R a.left m
  have C : Frame (support p Y) l (2^k) V := observed_frame R a.right n
  have root : P 0 = x := u.1
  have root' : V 0 = x := v.1
  have pin : x ∈ b.K := by rw [← L.src]; exact selected_fixed m
  have fix : T (P 0) = V 0 := by rw [root,root']; exact moved_fixed d R.valid a.left pin z
  obtain ⟨mt,rt⟩ := moves d R.valid a.left rel
  rw [same_support pl] at mt
  have copy : ∀ i ∈ ball (4*2^k+1), (T ∘ P) i ∈ support p Y := fun _ hi => mt (A.mem _ hi)
  have sp (i) (hi : i ∈ ball (4*2^k)) :
      Spokes l ((T ∘ P) i) (fan (T ∘ P) i) 0.01 :=
    transport_spokes (T := T) hl R.int.2.1 (A.spokes i hi) fun a =>
      rt _ (A.mem _ (step_mem hi a)) _ (A.mem _ (in_ball.mpr (Nat.le_succ_of_le (in_ball.mp hi))))
  apply C.continue_of hl copy sp fix
  have hw := equal_witness a.sig a.pins m
  have e : first p (entries r j p X) (p.wrap (P (1,0))) =
      first p (entries r j p Y) (p.wrap (V (1,0))) := congrArg Prod.fst hw
  have i : (1,0) ∈ ball (4*2^k+1) := in_ball.mpr (by change 1 ≤ 4*2^k+1; omega)
  obtain ⟨c,mc,ec⟩ := support_wrap (A.mem _ i)
  obtain ⟨g,mg,eg⟩ := support_wrap (C.mem _ i)
  obtain ⟨tm,te,_⟩ := L.label (x := P (1,0)) (Finset.mem_image.mpr ⟨c,mc,ec⟩)
  apply close_lifts (first_inj a.oy.1 a.oy.2 tm (Finset.mem_image.mpr ⟨g,mg,eg⟩) (te.symm.trans e))
  have far := rt _ (A.mem _ i) _ (A.mem _ (zero_mem _))
  change ‖(T (P (1,0))-T (P 0))-(P (1,0)-P 0)‖ ≤ _ at far
  rw [fix] at far
  have bound := norm_sub_le_norm_sub_add_norm_sub (T (P (1,0))-V 0) (P (1,0)-P 0) (V (1,0)-V 0)
  rw [sub_sub_sub_cancel_right] at bound
  have h₁ := first_len hl A
  have h₂ := first_len hl C
  have h₃ : (100:ℝ) ≤ r.a.M j := by
    exact_mod_cast (show 100 ≤ r.a.M j by have := Nat.one_le_pow k 2 (by decide); omega)
  have h₄ : l ≤ 1.001*r.spacing j := fr.bounds.2
  change ‖T (P (1,0))-V (1,0)‖ ≤ _
  rw [a.left.1]
  linarith [norm_sub_le (P (1,0)-P 0) (V (1,0)-V 0),
    mul_le_mul_of_nonneg_right R.int.2.1 (norm_nonneg (P (1,0)-P 0)),
    mul_le_mul_of_nonneg_right h₃ fr.pos.le,fr.pos]

def Signal (r : Run) (j : ℕ) (p : Period) (X : Cloud) (b : Record) (y : b.Space)
    (x : Plane) (k : ℕ) :=
  ∃ f ∈ tests (2^k), r.a.b/4 ≤ Real.sqrt (2^k) *
    frob (f (moved p b y ∘ observed r j p X x k))

theorem signal (R : Ready r j) (hx : r.admissible j p X) (m : (x,k) ∈ selections r j p X)
    (Q : Measure b.Space) (hQ : OnPiece B r γ j p b Q)
    (e : ∀ z ∈ B.piece r γ j p b, ∃ Y, r.admissible j p Y ∧ (x,k) ∈ selections r j p Y ∧
      witness r j p X x k = witness r j p Y x k ∧
        ∀ i ∈ ball (4*2^k+1), moved p b z (observed r j p X x k i) = observed r j p Y x k i) :
    Signal r j p X b (∫ z, z ∂Q) x k := by
  let a := witness r j p X x k
  let P := observed r j p X x k
  have f : testAt k a ∈ tests (2^k) := (large_reading R hx m).1
  have inst := hQ.1
  have t := Avg.read (P := fun z => moved p b z ∘ P) (Avg.placed hQ.2.1 p P) f
  have u : r.a.b/4 ≤ reading k a (moved p b (∫ z, z ∂Q) ∘ P) := by
    refine le_trans ?_ t.2.le
    apply signed_average t.1
    filter_upwards [hQ.2.2] with z hz
    obtain ⟨Y,hy,my,ey,cy⟩ := e z hz
    have v : testAt k a (moved p b z ∘ P) = testAt k a (observed r j p Y x k) :=
      test_shift (z := 0) (one_le_pow₀ (by decide)) (fun i hi => by
        rw [add_zero]; exact cy i (in_ball.mpr (Nat.le_succ_of_le (in_ball.mp hi)))) f
    unfold reading
    rw [v,show a = _ from ey]
    exact (large_reading R hy my).2
  exact ⟨_,f,u.trans (mul_le_mul_of_nonneg_left (project_le _ _ _) (Real.sqrt_nonneg _))⟩

end Orient.Rec.Fibre
