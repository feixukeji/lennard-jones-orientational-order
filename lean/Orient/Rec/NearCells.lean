import Orient.Rec.Active
import Orient.Rec.Cells

noncomputable section
open LJ Set Filter
open scoped Classical
namespace Orient.Rec
open Concrete.Code

def neighbours (p : Period) (k : ℕ) (z : Plane) (R : ℕ := 1) :=
  let I := Finset.Icc (-(2*R+1:ℤ)) (2*R+1)
  let w := Record.cellIndex p k z
  (I ×ˢ I).image fun a => ((w.1+a.1)%k,(w.2+a.2)%k)

lemma neighbours_bound (p : Period) (k : ℕ) (z : Plane) (R : ℕ) :
    (neighbours p k z R).card ≤ (4*R+3)^2 := by
  unfold neighbours
  refine le_trans Finset.card_image_le ?_
  rw [Finset.card_product,Int.card_Icc]
  rw [pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

lemma neighbours_card (p : Period) (k : ℕ) (z : Plane) :
    (neighbours p k z).card ≤ 49 := neighbours_bound p k z 1

private lemma round_near {L x z : ℝ} {k R : ℕ} (hL : 0 < L) (hk : 0 < k)
    (hx : x/L ∈ Ico (0:ℝ) 1) (v : ℤ)
    (h : |x-z+v*L| ≤ 4/3*(R*(L/k))) :
    ∃ i ∈ Finset.Icc (-(2*R+1:ℤ)) (2*R+1), (⌊k*z/L⌋ + i) % k = ⌊k*x/L⌋ := by
  let a := ⌊k*x/L⌋
  let b := ⌊k*z/L⌋
  have h₁ : (0:ℝ) ≤ k*x/L := by rw [mul_div_assoc]; exact mul_nonneg (by positivity) hx.1
  have h₂ : k*x/L < (k:ℝ) := by
    rw [mul_div_assoc]; exact mul_lt_of_lt_one_right (by positivity) hx.2
  have hg : |k*x/L-k*z/L+(k:ℝ)*v| ≤ 4/3*R := by
    have e := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)) hL.le
    rw [show k*x/L-k*z/L+(k:ℝ)*v = k*(x-z+v*L)/L by field_simp,
      abs_div,abs_mul,abs_of_pos hL,abs_of_nonneg (Nat.cast_nonneg _)]
    exact e.trans (by field_simp; exact le_rfl)
  have r := Nat.cast_nonneg (α := ℝ) R
  have lo : -(2*R+1:ℝ) ≤ (a:ℝ) + k*v - b := by
    unfold a b
    linarith [(abs_le.mp hg).1,Int.lt_floor_add_one (k*x/L),Int.floor_le (k*z/L)]
  have hi : (a:ℝ) + k*v - b ≤ 2*R+1 := by
    unfold a b
    linarith [(abs_le.mp hg).2,Int.floor_le (k*x/L),Int.lt_floor_add_one (k*z/L)]
  refine ⟨a+k*v-b,Finset.mem_Icc.mpr ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩,?_⟩
  change (b+(a+k*v-b)) % k = a
  rw [show b+(a+k*v-b) = a+k*v by ring,Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (Int.floor_nonneg.mpr h₁) (Int.floor_lt.mpr (by simpa using h₂))

lemma close_index_radius {p : Period} {x z : Plane} {k R : ℕ} (hk : 0 < k) (hx : x ∈ p.domain)
    (h : sepDist p x z < R*(p.L/k)) : Record.cellIndex p k x ∈ neighbours p k z R := by
  obtain ⟨v,hv⟩ := p.sep_approx h
  have e := (gauge_bound p _).trans (mul_le_mul_of_nonneg_left hv.le
    (by norm_num : (0:ℝ) ≤ 4/3))
  change max |p.u _| |p.v _| ≤ _ at e
  rw [(p.uv_shift _ _).1,(p.uv_shift _ _).2,(p.uv_sub _ _).1,(p.uv_sub _ _).2] at e
  obtain ⟨a,ha,ea⟩ := round_near p.pos hk ((p.mem_iff x).mp hx).1 v.1 (max_le_iff.mp e).1
  obtain ⟨b,hb,eb⟩ := round_near p.pos hk ((p.mem_iff x).mp hx).2 v.2 (max_le_iff.mp e).2
  exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,Prod.ext ea eb⟩

lemma close_index {p : Period} {x z : Plane} {k : ℕ} (hk : 0 < k) (hx : x ∈ p.domain)
    (h : sepDist p x z < p.L/k) : Record.cellIndex p k x ∈ neighbours p k z :=
  close_index_radius hk hx (by simpa using h)

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {N : ℕ → Finset Plane}

lemma buffer_small (w : Window) : ∀ᶠ a in table w, ∀ i : ℕ, 6*a.buffer+40 ≤ a.R i := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  filter_upwards [knobs_large (by decide : 14 < 26) 1] with h hB
  filter_upwards [eventually_ge_atTop (6*(⌈h 1⌉₊:ℝ)+40)] with β hb
  intro t _ i
  change 6*⌈h 1⌉₊+40 ≤ ⌈β^2⌉₊*⌈h 14⌉₊^i
  have g : 0 < ⌈h 14⌉₊ := Nat.ceil_pos.mpr (by linarith)
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (pow_pos g _))
  exact_mod_cast show (6*(⌈h 1⌉₊:ℝ)+40) ≤ ⌈β^2⌉₊ by
    nlinarith [Nat.le_ceil (β^2),Nat.cast_nonneg (α := ℝ) ⌈h 1⌉₊]

lemma fixed_near (hx : r.admissible j p X) (buf : ∀ i, 6*r.a.buffer+40 ≤ r.a.R i)
    (h : Hierarchy p (step r j) (active r j p X) N) (i : ℕ) {x : Plane}
    (hx' : x ∈ fixed r j p X) :
    x ∈ (late r j p X i).image Prod.fst ∨
    ∃ z ∈ N i, sepDist p x z < r.a.R i*r.spacing j := by
  have t : 0 < step r j i := h.pos i
  unfold step at t
  rcases Finset.mem_union.mp hx' with a|a
  · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp a
    rcases lt_or_ge (r.a.topBit i) y.2 with e|e
    · exact .inl (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy,e⟩))
    obtain ⟨z,hz,d⟩ := (h.net i).cover y.1
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy,e⟩)))
    unfold step at d
    exact .inr ⟨z,hz,by linarith⟩
  obtain ⟨y,hy,he⟩ := (Finset.mem_filter.mp a).2
  obtain ⟨z,hz,d⟩ := (h.net i).cover y (Finset.mem_union_left _ hy)
  have w : 6*(r.a.buffer:ℝ)+40 ≤ r.a.R i := by exact_mod_cast buf i
  unfold step at d
  right
  exact ⟨z,hz,by linarith [p.sep_triangle x y z,mul_le_mul_of_nonneg_right w (spacing_pos hx).le]⟩

lemma cell_count (hx : r.admissible j p X) (buf : ∀ i, 6*r.a.buffer+40 ≤ r.a.R i)
    (h : Hierarchy p (step r j) (active r j p X) N) {i l : ℕ}
    (scale : 2^l*r.a.R i ≤ r.a.M j) :
    ((fixed r j p X).image (Record.cellIndex p (2^l))).card ≤
      (late r j p X i).card + 49*(N i).card := by
  let idx := Record.cellIndex p (2^l)
  let F := neighbours p (2^l)
  let T := late r j p X i
  have le : r.a.R i*r.spacing j ≤ p.L/((2^l:ℕ):ℝ) := by
    rw [hx.1,le_div_iff₀ (by positivity),mul_comm _ ((2^l:ℕ):ℝ),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast scale) (spacing_pos hx).le
  have ss : (fixed r j p X).image idx ⊆ T.image (idx ∘ Prod.fst) ∪ (N i).biUnion F := by
    intro z hz
    obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp hz
    rcases fixed_near hx buf h i hx' with a|⟨y,hy,e⟩
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp a
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem (idx ∘ Prod.fst) hy)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨y,hy,close_index (by positivity) (fixed_domain hx hx') (e.trans_le le)⟩)
  refine (Finset.card_le_card ss).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le (Finset.card_biUnion_le.trans ?_)))
  simpa [mul_comm] using Finset.sum_le_sum (s := N i) (fun z _ => neighbours_card p (2^l) z)

end Orient.Rec
