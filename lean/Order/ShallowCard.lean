import Order.PairSlots

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q D : ℝ} (G : Net b p y l q)

include G in
lemma shallow_card (hl : 0 < l) (hq : q ≤ 1/100)
    (card : (b.placed p y).card = b.fixed+b.free)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (hd : 0 ≤ D) :
    ((shallow p b y D).card:ℝ) ≤ b.fixed*(16*D/l+5)^2 := by
  have count : b.K.card ≤ b.fixed := by
    rw [fixed]
    exact card_image_le.trans (by rw [card_univ,Fintype.card_fin])
  let S (x : Plane) := univ.filter fun i => sepDist p (y i) x < D
  have each (x : Plane) : ((S x).card:ℝ) ≤ (16*D/l+5)^2 := by
    rw [show 16*D/l = 4*D/(l/4) by ring]
    exact Rec.period_count (s := S x) (z := x) (by positivity : 0 < l/4) hd
      ((G.free_apart hl hq card).mono (filter_subset _ _)) (fun _ hi => (mem_filter.mp hi).2)
  have eq : shallow p b y D = b.K.biUnion S := by
    ext i
    simp [shallow,S]
  rw [eq]
  have total := sum_le_sum (s := b.K) fun x _ => each x
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum] at total
  exact (Nat.cast_le.mpr card_biUnion_le).trans (total.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (sq_nonneg _)))

lemma shallow_spokes (hl : 0 < l) (hq : q ≤ 1/100)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) {v : Lattice} (hv : v ≠ 0)
    (I : Finset G.Sites) (near : ∀ s ∈ I, ¬ G.pairDeep s v)
    (touch : ∀ s ∈ I, G.touches s v) :
    (I.card:ℝ) ≤ 12*8100^2 * ‖pt v‖^2 * b.fixed := by
  have len : 1 ≤ ‖pt v‖ := Mod.tri_le hv 1
  let J := shallow p b y (504*‖pt v‖*l)
  let S : Finset G.Sites := J.image G.ext.map ×ˢ univ
  have inside (s : G.Sites) (act : s.1 ∈ G.ext.active)
      (low : G.distance s < 504*‖pt v‖) : s ∈ S := by
    obtain ⟨i,_,eq⟩ := mem_image.mp act
    refine mem_product.mpr ⟨mem_image.mpr ⟨i,?_,eq⟩,mem_univ _⟩
    by_contra miss
    apply low.not_ge
    have : Nonempty ↥b.K := ⟨⟨pin.choose,pin.choose_spec⟩⟩
    rw [distance,← eq,G.ext.positions,depth,le_div_iff₀ hl]
    refine le_ciInf fun x => le_of_not_gt fun close => ?_
    exact miss (mem_filter.mpr ⟨mem_univ _,x.val,x.property,close⟩)
  have sub : I ⊆ S ∪ S.image (move G.frame v).symm := by
    intro s hs
    have low : G.distance s < 500*‖pt v‖ := lt_of_not_ge (near s hs)
    rcases touch s hs with act|act
    · exact mem_union_left _ (inside s act (by linarith only [low,len]))
    have last : G.distance (move G.frame v s) < 504*‖pt v‖ := by
      linarith only [low,len,route_length v,(abs_le.mp (G.distance_gap hl pin s v)).2]
    exact mem_union_right _ (mem_image.mpr ⟨_,inside _ act last,Equiv.symm_apply_apply _ _⟩)
  have count : I.card ≤ 12*J.card := by
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    rw [card_image_of_injective _ (move G.frame v).symm.injective]
    unfold S
    rw [card_product,card_image_of_injective _ G.ext.map.injective,card_univ,Fintype.card_fin]
    omega
  have scale : 16*(504*‖pt v‖*l)/l+5 ≤ 8100*‖pt v‖ := by
    rw [← mul_assoc,mul_div_cancel_right₀ _ hl.ne']
    linarith only [len]
  have size : (J.card:ℝ) ≤ b.fixed*(8100*‖pt v‖)^2 :=
    (G.shallow_card hl hq card fixed (by positivity : 0 ≤ 504*‖pt v‖*l)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) scale 2) (Nat.cast_nonneg _))
  refine (Nat.cast_le.mpr count).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left size (by norm_num : (0:ℝ) ≤ 12)).trans_eq (by ring)

end Orient.Vib.Pinned.Net
