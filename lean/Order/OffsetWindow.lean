import Order.OffsetEstimate

noncomputable section
open LJ Real Finset
namespace Orient.Vib
open Concrete Rec.Fibre

theorem offset_window {b : Record} {p : Period} {y : b.Space} {l B C : ℝ}
    {f : Fans b p y l} (g : MovingFrame f) (I : Finset (Fin b.free))
    (k : ℕ) (hb : 5 ≤ B)
    (c : ∀ i : ↥I, AtRoot p b y l (8*((2^(Nat.clog 2 ⌈2*B⌉₊+k):ℕ):ℝ)) i.val)
    (d : ∀ i, DiscFrame (c i) f) (hl : 0 < l)
    (small : ∀ i, (f i).tolerance ≤ 1/100)
    (hc : 0 < C) (rig : Mesh.DiscreteRigidity C) :
    let E := (∑ i, (f i).tolerance^2) + spokeError f g.angle
    ∃ R : ↥I → ℝ, (∀ i, 0 ≤ R i ∧ ∀ v ∈ offsets (B*2^k),
      ‖(c i).reference ((d i).axes g.angle 0) v - triPoint l v‖ ≤ R i) ∧
      (∑ i, (R i)^2) ≤ offsetConstant C * l^2*(5*B*2^k)^3 * E := by
  intro E
  let J := Nat.clog 2 ⌈2*B⌉₊+k
  obtain ⟨R,cap,pay⟩ := offset_estimate (k := J) g I c d hl small hc rig
  obtain ⟨lo,hi⟩ := Mesh.window_size hb k
  have hl' : 2*(B*2^k) ≤ ((2^J:ℕ):ℝ) := by rw [← mul_assoc]; exact lo
  have sz : (2:ℝ)^J ≤ 5*B*2^k := by exact_mod_cast hi
  refine ⟨R,fun i => ⟨(cap i).1,?_⟩,pay.trans ?_⟩
  · intro v hv
    have b : ⌈2*(B*2^k)⌉₊ ≤ 2^J := Nat.ceil_le.mpr hl'
    have inb := (mem_erase.mp (mem_filter.mp hv).1).2
    have big : v ∈ Concrete.box (2^J) := by
      simp only [Concrete.box,mem_product,mem_Icc] at inb ⊢
      omega
    apply (cap i).2 v big
    push_cast at hl'
    linarith only [hl',((offsets_iff _ _).mp hv).2,norm_nonneg (pt v)]
  have root : 0 ≤ spokeError f g.angle :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have ep : 0 ≤ E := add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) root
  have pos : 0 ≤ offsetConstant C := by unfold offsetConstant; positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) sz _) (by positivity)) ep

end Orient.Vib
