import Order.GraphDrive

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q A B : ℝ} (G : Net b p y l q)

def observedRoots (s : G.Sites) (M : ℕ) (B : ℝ) (k : ℕ) :=
  (G.core B k).filter fun h =>
    ∃ v ∈ Mod.listSites B k, ∃ z ∈ ball M,
      (move G.frame v h).1 = (move G.frame z s).1

lemma observed_count (hl : 0 < l) (hq : q ≤ 1/100)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (ha : 1 ≤ A) (hb : 5 ≤ B) {M : ℕ} (hm : 0 < M)
    (s : G.Sites) (upper : G.distance s ≤ A*M) (k : ℕ) :
    ((G.observedRoots s M B k).card:ℝ) ≤ 6*(16*(A+4)+5)^2*(M:ℝ)^2 := by
  let T := B*2^k
  have tp : 0 < T := by
    have bp : 0 < B := by linarith only [hb]
    unfold T
    positivity
  let J := univ.filter fun i : Fin b.free =>
    sepDist p (y i) (G.ext.layout.lift s.1) < (A+4)*M*l
  have sub : G.observedRoots s M B k ⊆ J.image G.ext.map ×ˢ univ := by
    intro h hh
    obtain ⟨core,v,hv,z,hz,meet⟩ := mem_filter.mp hh
    obtain ⟨i,hi,eq⟩ := mem_image.mp (mem_product.mp core).1
    refine mem_product.mpr ⟨mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩,mem_univ _⟩
    have deep : 200*T ≤ G.distance h := by
      obtain ⟨x,hx⟩ := pin
      let : Nonempty ↥b.K := ⟨⟨x,hx⟩⟩
      unfold distance depth
      rw [← eq,G.ext.positions,le_div_iff₀ hl,
        show 200*T*l = listDepth B l*2^k by unfold T listDepth; ring]
      refine le_ciInf fun u => le_of_not_gt fun close => ?_
      exact mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,u.val,u.property,close⟩)
    have len : (hex v:ℝ) ≤ 6/5*T :=
      (Nat.cast_le.mpr (list_distance (T := T) hv)).trans (width_le tp.le)
    have rad : (hex z:ℝ) ≤ M := by exact_mod_cast Rec.Fibre.in_ball.mp hz
    have same : G.distance (move G.frame v h) = G.distance (move G.frame z s) := by
      unfold distance
      rw [meet]
    have short : 3*T < (A+2)*M := by
      linarith only [tp,deep,upper,same,len,rad,(abs_le.mp (G.distance_gap hl pin h v)).1,
        (abs_le.mp (G.distance_gap hl pin s z)).2]
    have left := move_dist G.frame hl h v
    have right := move_dist G.frame hl s z
    rw [← eq,G.ext.positions,meet] at left
    rw [p.sep_symm] at right
    refine (p.sep_triangle _ _ _).trans_lt ((add_le_add left right).trans_lt ?_)
    rw [← add_mul]
    exact mul_lt_mul_of_pos_right (by linarith only [len,rad,short,tp]) hl
  have count : (J.card:ℝ) ≤ (16*(A+4)+5)^2*(M:ℝ)^2 := by
    have ap := zero_lt_one.trans_le ha
    refine (Rec.period_count (s := J) (z := G.ext.layout.lift s.1)
      (by positivity : 0 < l/4) (by positivity : 0 ≤ (A+4)*M*l)
      ((G.free_apart hl hq card).mono (filter_subset _ _)) (fun _ hi => (mem_filter.mp hi).2)).trans ?_
    rw [show 4*((A+4)*M*l)/(l/4) = 16*(A+4)*M from
      (div_eq_iff (by positivity)).mpr (by ring),← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (by linarith only [show (1:ℝ) ≤ M by exact_mod_cast hm]) 2
  refine (Nat.cast_le.mpr (card_le_card sub)).trans ?_
  rw [card_product,card_image_of_injective _ G.ext.map.injective,card_univ,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_right count (by norm_num : (0:ℝ) ≤ 6)).trans_eq (by ring)

end Orient.Vib.Pinned.Net
