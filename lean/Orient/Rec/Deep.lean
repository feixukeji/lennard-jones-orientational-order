import Orient.Rec.Margin

noncomputable section
open LJ MeasureTheory Set Filter Topology
open scoped Classical
namespace Orient.Record
variable {b : Record} {p : Period} {ε : ℝ} {x y z : b.Space}

theorem rel_upper (h : b.rel p ε x y) (he : 0 ≤ ε) (i j : b.Label) :
    sepDist p (b.pos y i) (b.pos y j) ≤ (1+ε)*sepDist p (b.pos x i) (b.pos x j) := by
  rw [← div_le_iff₀' (by positivity : 0 < 1+ε)]
  apply le_ciInf
  intro v
  rw [div_le_iff₀' (by positivity)]
  apply (p.sep_le _ _ v).trans
  let w := (b.pos y i-b.pos x i)-(b.pos y j-b.pos x j)
  have u : ‖w‖ ≤ _ := h i j v
  rw [show b.pos y i-b.pos y j+p.shift v = b.pos x i-b.pos x j+p.shift v + w by
    unfold w; abel]
  exact (norm_add_le _ _).trans (by linarith)

theorem fibre_dist (h : b.rel p ε z x) (g : b.rel p ε z y) (he : 0 ≤ ε) (hs : ε ≤ 1/4)
    (i j : b.Label) :
    sepDist p (b.pos y i) (b.pos y j) ≤ 2*sepDist p (b.pos x i) (b.pos x j) := by
  have l := rel_lower h (by linarith) i j
  have u := rel_upper g he i j
  have a := p.sep_nonneg (b.pos z i) (b.pos z j)
  linarith [mul_le_mul_of_nonneg_right hs a]

end Orient.Record
namespace Orient.Rec
open Concrete.Code

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {b : Record} {γ : ℝ}

lemma bit_distance (hx : r.admissible j p X) (sel : Selections r j p X b)
    {a : Plane × Bits} (ha : a ∈ X) {k : ℕ} (hk : k ≤ r.a.topBit j) (hb : k ∈ a.2) :
    ∃ z, (z,k) ∈ b.selected ∧ sepDist p a.1 z ≤ 4*2^k*r.spacing j := by
  obtain ⟨z,⟨hz,he⟩,_⟩ := sel.2.2 k hk a ha hb
  let M := r.a.M j
  let n := M/2^k
  have mp : M ≠ 0 := by
    intro h
    have e : p.L = (M:ℝ)*r.spacing j := hx.1
    rw [h,Nat.cast_zero,zero_mul] at e
    exact p.pos.ne' e
  have fn : 2^k ≤ M := (Nat.pow_le_pow_right (by decide) (hk.trans (top_le j))).trans
    (Nat.pow_log_le_self _ mp)
  have hn : 0 < n := Nat.div_pos fn (by positivity)
  have bound : M ≤ 2*n*2^k := by
    have t := Nat.mod_lt M (by positivity : 0 < 2^k)
    have q : M % 2^k + 2^k*n = M := Nat.mod_add_div _ _
    have l := Nat.le_mul_of_pos_right (2^k) hn
    rw [show 2*n*2^k = 2*(2^k*n) by ring]
    omega
  refine ⟨z,hz,(p.sep_le_norm _ _).trans ((p.same_cell hn he).trans ?_)⟩
  rw [hx.1,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have h : (M:ℝ) ≤ 2*n*2^k := by exact_mod_cast bound
  change 2*((M:ℝ)*_) ≤ _
  linarith [mul_le_mul_of_nonneg_right h (spacing_pos hx).le]

theorem deep_zero {x y : b.Space} (hx : r.admissible j p X) (sel : Selections r j p X b)
    (pins : b.K = Finset.univ.image (fun i => p.wrap (b.pin i)))
    (hh : b.rel p r.a.ε b.lift x) (hy : b.rel p r.a.ε b.lift y)
    (he : 0 ≤ r.a.ε) (hs : r.a.ε ≤ 1/4) (hf : 8 < r.a.deepFactor)
    {i : Fin b.free} {k : ℕ} (hd : deep r j p b y i k) :
    ∀ a ∈ X, a.1 = p.wrap (x i) → k ∉ a.2 := by
  intro a ha e hk
  obtain ⟨z,mz,l⟩ := bit_distance hx sel ha hd.1 hk
  have hz : z ∈ b.K := (sel.2.1 _ mz).1
  have u := hd.2 z hz
  rw [pins] at hz
  obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hz
  have h := Record.fibre_dist hh hy he hs (.inr i) (.inl m)
  change sepDist p (y i) (b.pin m) ≤ 2*sepDist p (x i) (b.pin m) at h
  rw [e,p.sep_wrap] at l
  have w : sepDist p (y i) (p.wrap (b.pin m)) = sepDist p (y i) (b.pin m) := by
    rw [← p.sep_wrap (y i) (p.wrap _),p.wrap_eq (p.wrap_spec _).1,p.sep_wrap]
  rw [w] at u
  linarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hf
    (show (0:ℝ) < 2^k by positivity)) (spacing_pos hx)]

lemma deep_factor (w : Window) : ∀ᶠ a in table w, 8 < a.deepFactor := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  filter_upwards [knobs_large (by decide : 6 < 26) 8] with _ h
  exact .of_forall fun _ _ _ => h

end Orient.Rec
