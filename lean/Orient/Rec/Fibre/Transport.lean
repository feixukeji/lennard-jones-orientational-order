import Orient.Rec.Fibre.Factor
import Orient.Rec.Fibre.Tests

/-! Transport a positive placement by the affine rule of the book,
allowing for the period jump at its root. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {ℓ ε : ℝ} {x : Plane} {f : Fin 6 → Plane} {T : Plane → Plane}

lemma transport_spokes (hl : 0 < ℓ) (he : ε ≤ 1/1000) (h : Spokes ℓ x f 0.003)
    (t : ∀ i, ‖(T (f i)-T x)-(f i-x)‖ ≤ ε*‖f i-x‖) :
    Spokes ℓ (T x) (T ∘ f) 0.01 := by
  have d (i) : dist (T (f i)-T x) (f i-x) ≤ 0.002*ℓ := by
    rw [dist_eq_norm]
    exact (t i).trans (by
      linarith [(abs_le.mp (h.length i)).2,mul_le_mul_of_nonneg_right he (norm_nonneg (f i-x))])
  constructor
  · intro i
    rw [Function.comp_apply]
    exact (abs_sub_le _ ‖f i-x‖ _).trans ((add_le_add (abs_norm_sub_norm_le _ _) (h.length i)).trans
      (by rw [← dist_eq_norm]; linarith [d i]))
  intro i
  simp only [Function.comp_apply,← dist_eq_norm]
  refine (dist_triangle _ (f (i+1)-x) _).trans ((add_le_add (d _) (dist_triangle _ (rot6 (f i-x)) _)).trans ?_)
  rw [rot6.isometry.dist_eq,dist_comm (f i-x)]
  have st := h.step i
  rw [← dist_eq_norm] at st
  linarith [d i]

variable {S D : Set Plane} {s : ℕ} {X Y : Patch}

lemma frame_transport (hl : 0 < ℓ) (he : ε ≤ 1/1000)
    (m : MapsTo T S D)
    (r : ∀ x ∈ S, ∀ y ∈ S, ‖(T x-T y)-(x-y)‖ ≤ ε*‖x-y‖)
    (A : Frame S ℓ s X) (B : Frame D ℓ s Y) (e : T (X 0) = Y 0) :
    ∃ a, ∀ v ∈ ball (4*s+1), T (X v) = Y (turn a false v) := by
  have t (v) (hv : v ∈ ball (4*s)) : Spokes ℓ (T (X v)) (fan (T ∘ X) v) 0.01 :=
    transport_spokes (T := T) hl he (A.spokes _ hv) fun i =>
      r _ (A.mem _ (step_mem hv i)) _ (A.mem _ (in_ball.mpr (Nat.le_succ_of_le (in_ball.mp hv))))
  have u : |‖T (X (1,0))-T (X 0)‖-ℓ| ≤ 0.01*ℓ := by
    simpa only [fan,Function.comp_apply,zero_add,show eu 0 = (1,0) by rfl] using (t 0 (zero_mem _)).length 0
  rw [e,abs_le] at u
  have k : (1,0) ∈ ball (4*s+1) := in_ball.mpr (by change 1 ≤ 4*s+1; omega)
  obtain ⟨a,ha⟩ := B.full _ (zero_mem _) _ (m (A.mem _ k))
    (by intro eq; rw [eq,sub_self,norm_zero] at u; linarith) (by linarith)
  have u₀ : (T ∘ X) 0 = (Y ∘ turn a false) 0 := by simpa using e
  have u₁ : (T ∘ X) (1,0) = (Y ∘ turn a false) (1,0) := by
    change T (X (1,0)) = Y (turn a false (eu 0))
    rw [turn_eu,add_zero]
    simpa only [fan,zero_add] using ha.symm
  exact ⟨a,(B.rotate a).continue_of hl (fun _ hv => m (A.mem _ hv)) t u₀ u₁⟩

variable {p : Period} {b : Record} {z : b.Space}

lemma moved_copy (hc : (b.placed p b.lift).card = b.fixed+b.free) (z : b.Space)
    (i : b.Label × Lattice) : moved p b z (b.copies p b.lift i) = b.copies p z i := by
  have eq : ∀ j, p.wrap (b.lift j) = p.wrap (b.copies p b.lift i) → Sum.inr j = i.1 := by
    intro j e
    rw [Record.wrap_copies] at e
    exact Record.injective_of_card hc (Prod.ext e rfl)
  rw [moved]
  split
  next h =>
    have u := eq h.choose h.choose_spec
    generalize h.choose = j at u ⊢
    simp only [Record.copies,← u,Record.pos,Sum.elim_inr]
    abel
  next hn =>
    unfold Record.copies
    cases t : i.1 with
    | inl _ => rfl
    | inr j => exact (hn ⟨j,by rw [Record.wrap_copies,t]; rfl⟩).elim

lemma moved_period (hc : (b.placed p b.lift).card = b.fixed+b.free)
    (rel : b.rel p ε b.lift z) (he : ε ≤ 1/1000) (hl : 0 < ℓ)
    (i : Fin b.free) (A : Frame (support p (b.placed p b.lift)) ℓ s X)
    (B : Frame (support p (b.placed p z)) ℓ s Y)
    (x₀ : X 0 = p.wrap (b.lift i)) (y₀ : Y 0 = p.wrap (z i)) :
    ∃ a w, ∀ v ∈ ball (4*s+1), moved p b z (X v) = Y (turn a false v) + p.shift w := by
  obtain ⟨u,hu⟩ := (p.wrap_spec (b.lift i)).2
  obtain ⟨v,hv⟩ := (p.wrap_spec (z i)).2
  let w := v-u
  let T := fun y => moved p b z y - p.shift w
  have t (a) : T (b.copies p b.lift a) = b.copies p z a - p.shift w := by
    unfold T; rw [moved_copy hc]
  have e : T (X 0) = Y 0 := by
    have ex : X 0 = b.copies p b.lift (.inr i,-u) := by
      change _ = b.lift i+p.shift (-u)
      rw [p.shift_neg,← sub_eq_add_neg,eq_sub_iff_add_eq,x₀]; exact hu.symm
    rw [ex,t,y₀]
    change z i+p.shift (-u)-p.shift (v-u) = _
    rw [p.shift_neg,p.shift_sub]
    exact (show z i + -p.shift u-(p.shift v-p.shift u) = z i-p.shift v by abel).trans
      (sub_eq_iff_eq_add.mpr hv)
  rw [← Record.range_copies] at A B
  have m : MapsTo T (range (b.copies p b.lift)) (range (b.copies p z)) := by
    rintro _ ⟨a,rfl⟩
    exact ⟨(a.1,a.2-w),by rw [t,Record.copies,Record.copies,p.shift_sub]; abel⟩
  obtain ⟨a,h⟩ := frame_transport hl he m (by
    rintro _ ⟨a,rfl⟩ _ ⟨c,rfl⟩
    rw [t,t,sub_sub_sub_cancel_right]
    exact Record.rel_copies rel a c) A B e
  exact ⟨a,w,fun _ hm => sub_eq_iff_eq_add.mp (h _ hm)⟩

lemma moved_chart (hc : (b.placed p b.lift).card = b.fixed+b.free)
    (rel : b.rel p ε b.lift z) (he : ε ≤ 1/1000) (hl : 0 < ℓ)
    (i : Fin b.free) (A : Frame (support p (b.placed p b.lift)) ℓ s X)
    (B : Frame (support p (b.placed p z)) ℓ s Y)
    (x₀ : X 0 = p.wrap (b.lift i)) (y₀ : Y 0 = p.wrap (z i)) :
    ∃ a w, ∀ v ∈ ball (4*s+1), moved p b z (X v) = Y (turn a false v) + w := by
  obtain ⟨a,w,h⟩ := moved_period hc rel he hl i A B x₀ y₀
  exact ⟨a,p.shift w,h⟩

lemma moved_tests {k : ℕ} {τ : ℝ} (hl : 0 < ℓ) (ht : 0 < τ) (hs : τ ≤ 1/1000)
    (hc : (b.placed p b.lift).card = b.fixed+b.free)
    (rel : b.rel p ε b.lift z) (he : ε ≤ 1/1000) (i : Fin b.free)
    (g : 0 < gateOn (support p (b.placed p b.lift)) ℓ τ (p.wrap (b.lift i)) (2^k))
    (h : 0 < gateOn (support p (b.placed p z)) ℓ τ (p.wrap (z i)) (2^k)) :
    let U := chart (support p (b.placed p b.lift)) ℓ τ (p.wrap (b.lift i)) (2^k)
    let V := chart (support p (b.placed p z)) ℓ τ (p.wrap (z i)) (2^k)
    ((tests (2^k)).map (fun f => frob (f (moved p b z ∘ U)))).Perm (lengths V 0 k) := by
  intro U V
  obtain ⟨a,ha⟩ := chart_of_gate hl ht hs g
  obtain ⟨c,hc'⟩ := chart_of_gate hl ht hs h
  obtain ⟨u,w,t⟩ := moved_chart hc rel he hl i (frame_of_factor hl ht hs a ha.ne')
    (frame_of_factor hl ht hs c hc'.ne') a.1 c.1
  have e := tests_perm (s := 2^k) (X := moved p b z ∘ U) (Y := V) (z := w)
    (Nat.one_le_pow _ _ (by decide)) u fun v hv => t v (in_ball.mpr (Nat.le_succ_of_le (in_ball.mp hv)))
  simpa only [List.map_map,lengths,zero_add,Function.comp_def] using e.map frob

end Orient.Rec.Fibre
