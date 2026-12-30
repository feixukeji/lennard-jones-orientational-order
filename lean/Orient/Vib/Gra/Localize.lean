import Orient.Vib.Gra.RootSum
import Orient.Vib.Gra.Occupied

/-! Localize the actual periodic correction, with one set of relative
periods throughout a fibre. -/
noncomputable section
open LJ Finset Orient.Concrete
open scoped Classical
namespace Orient.Vib.Root

variable {ι : Type} {p : Period} {η L δ t : ℝ} {U : Correction}

theorem periodic_rank (h : small η L δ U) (hp : L ≤ p.L) (r : 8*t ≤ p.L)
    (hd : 0 ≤ δ) (ht : 0 < t) (I : Finset ι) (x : ι → Plane) (z : ι → ι → Plane)
    (sep : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → η < sepDist p (p.wrap (x j)) (p.wrap (x k)))
    (rep : ∀ i j, p.wrap (z i j) = p.wrap (x j))
    (close : ∀ i ∈ I, ∀ j ∈ I, sepDist p (z i j) (z i i) < t/2 → ‖z i j-z i i‖ ≤ t/2) :
    |eval p U x I - ∑ i ∈ I, planeRank U (z i) I i t| ≤ I.card*cost δ t I.card := by
  have e (i) : eval p U x = eval p U (z i) := by
    funext S
    simp only [eval,Orient.rep,rep]
  have w (i) (hi : i ∈ I) :
      |ranked I (eval p U x) i-planeRank U (z i) I i t| ≤ cost δ t I.card := by
    rw [e i]
    apply ranked_plane h hp r hd ht hi _ (close i hi)
    intro j hj k hk ne
    have a := sep_wrap p (z i j) (z i k)
    rw [rep,rep] at a
    exact (sep j hj k hk ne).trans_le a
  have a := (abs_sum_le_sum_abs _ _).trans (sum_le_sum w)
  rw [sum_sub_distrib,rank_expansion,show eval p U x ∅ = 0 by simp [eval,h.1.1],
    sub_zero,sum_const,nsmul_eq_mul] at a
  exact a

lemma rank_all [Fintype ι] (h : small η L δ U) (hp : L ≤ p.L) (r : 8*t ≤ p.L)
    (hd : 0 ≤ δ) (ht : 0 < t) (x : ι → Plane) (z : ι → ι → Plane)
    (sep : ∀ j k, j ≠ k → η < sepDist p (p.wrap (x j)) (p.wrap (x k)))
    (rep : ∀ i j, p.wrap (z i j) = p.wrap (x j))
    (close : ∀ i j, sepDist p (z i j) (z i i) < t/2 → ‖z i j-z i i‖ ≤ t/2)
    {N : ℕ} (card : Fintype.card ι = N) :
    |eval p U x univ - ∑ i, planeRank U (z i) univ i t| ≤ N*cost δ t N := by
  have a := periodic_rank h hp r hd ht univ x z (fun i _ j _ => sep i j) rep
    (fun i _ j _ => close i j)
  rw [card_univ,card] at a
  exact a

abbrev Labels (b : Record) := Fin b.fixed ⊕ Fin b.free

def copyAt (b : Record) (p : Period) (x : b.Space) (v : Labels b → Labels b → Lattice)
    (i j : Labels b) := b.pos x j + p.shift (v i j)

variable {b : Record} {x y : b.Space}

lemma choose_periods (p : Period) (y : b.Space) (ht : 0 < t) :
    ∃ v : Labels b → Labels b → Lattice, (∀ i, v i i = 0) ∧ ∀ i j,
      sepDist p (b.pos y j) (b.pos y i) < t →
        ‖copyAt b p y v i j-b.pos y i‖ < t := by
  have a (i j : Labels b) : ∃ w, (j = i → w = 0) ∧
      (sepDist p (b.pos y j) (b.pos y i) < t →
        ‖b.pos y j + p.shift w - b.pos y i‖ < t) := by
    by_cases e : j = i
    · subst j
      exact ⟨0,fun _ => rfl,fun _ => by simpa [Period.shift,triPoint_zero] using ht⟩
    by_cases d : sepDist p (b.pos y j) (b.pos y i) < t
    · rw [sepDist] at d
      obtain ⟨w,hw⟩ := exists_lt_of_ciInf_lt d
      exact ⟨w,fun h => (e h).elim,fun _ => by rw [add_sub_right_comm]; exact hw⟩
    exact ⟨0,fun _ => rfl,fun h => (d h).elim⟩
  choose v c d using a
  exact ⟨v,fun i => c i i rfl,d⟩

lemma period_gap {v w : Lattice} (ne : v ≠ w) : p.L ≤ ‖p.shift v-p.shift w‖ := by
  rw [Period.shift,Period.shift,← map_sub,LinearIsometryEquiv.norm_map,triPoint_sub]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_triPoint_sq]
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_hexNat ⟨_,sub_ne_zero.mpr ne⟩)

lemma near_period {ε : ℝ} (e : ε ≤ 1/4) (h : b.rel p ε y x) (i j : Labels b)
    (v : Lattice) (hx : ‖b.pos x j-b.pos x i+p.shift v‖ < t/2) :
    ‖b.pos y j-b.pos y i+p.shift v‖ < t := by
  let a := b.pos x j-b.pos x i+p.shift v
  let u := b.pos y j-b.pos y i+p.shift v
  have w : ‖a-u‖ ≤ ε*‖u‖ := by
    rw [show a-u = b.pos x j-b.pos y j-(b.pos x i-b.pos y i) by unfold a u; abel]
    exact h j i v
  have h0 := norm_le_norm_sub_add u a
  rw [norm_sub_rev] at h0
  change ‖a‖ < t/2 at hx
  change ‖u‖ < t
  linarith [mul_le_mul_of_nonneg_right e (norm_nonneg u),norm_nonneg u]

lemma close_at {ε : ℝ} (e : ε ≤ 1/4) (h : b.rel p ε y x) (r : 8*t ≤ p.L) (ht : 0 < t)
    {v : Labels b → Labels b → Lattice} (z : ∀ i, v i i = 0)
    (c : ∀ i j, sepDist p (b.pos y j) (b.pos y i) < 2*t →
      ‖copyAt b p y v i j-b.pos y i‖ < 2*t)
    (i j : Labels b) (d : sepDist p (copyAt b p x v i j) (copyAt b p x v i i) < t/2) :
    ‖copyAt b p x v i j-copyAt b p x v i i‖ ≤ t/2 := by
  simp only [copyAt,z,show p.shift 0 = 0 by simp [Period.shift,triPoint_zero],add_zero] at d ⊢
  rw [sepDist] at d
  obtain ⟨w,hw⟩ := exists_lt_of_ciInf_lt d
  let u := v i j+w
  have dx : ‖b.pos x j-b.pos x i+p.shift u‖ < t/2 := by
    rw [show p.shift u = p.shift (v i j)+p.shift w by
      simp only [u,Period.shift,triPoint_add,map_add],← add_assoc,← add_sub_right_comm]
    exact hw
  have dy := near_period e h i j u dx
  have b0 := c i j ((sep_le p _ _ u).trans_lt (dy.trans (by linarith)))
  rw [copyAt,add_sub_right_comm] at b0
  have eq : v i j = u := by
    by_contra hn
    have gap := period_gap (p := p) hn
    rw [show p.shift (v i j)-p.shift u = (b.pos y j-b.pos y i+p.shift (v i j)) -
      (b.pos y j-b.pos y i+p.shift u) by abel] at gap
    linarith [norm_sub_le (b.pos y j-b.pos y i+p.shift (v i j)) (b.pos y j-b.pos y i+p.shift u)]
  rw [add_sub_right_comm,eq]
  exact dx.le

def planeSum (p : Period) (U : Correction) (b : Record) (x : b.Space)
    (v : Labels b → Labels b → Lattice) (t : ℝ) :=
  ∑ i, planeRank U (copyAt b p x v i) univ i t

private lemma central (p : Period) (U : Correction) (b : Record) (x : b.Space) :
    eval p U (b.pos x) univ = U p (b.placed p x) := by
  rw [vertices_eq,eval]
  apply congrArg (U p)
  exact image_congr (fun i _ => rfl)

theorem localize (h : small η L δ U) (hp : L ≤ p.L) (r : 8*t ≤ p.L)
    (hd : 0 ≤ δ) (ht : 0 < t) (y : b.Space) :
    ∃ v : Labels b → Labels b → Lattice, (∀ i, v i i = 0) ∧
      (∀ i j, sepDist p (b.pos y j) (b.pos y i) < 2*t →
        ‖copyAt b p y v i j-b.pos y i‖ < 2*t) ∧
      ∀ x : b.Space, b.rel p (1/4) y x → separated p η (b.placed p x) →
      (b.placed p x).card = b.fixed+b.free →
      |U p (b.placed p x)-planeSum p U b x v t| ≤
        ((b.fixed:ℝ)+b.free)*cost δ t (b.fixed+b.free) := by
  obtain ⟨v,hv,hc⟩ := choose_periods p y (show 0 < 2*t by positivity)
  refine ⟨v,hv,hc,fun x hx hs hcard => ?_⟩
  have m (i) : vertex b p x i ∈ b.placed p x := by
    rw [vertices_eq]; exact mem_image_of_mem _ (mem_univ i)
  have sp (i j : Labels b) (ne : i ≠ j) :
      η < sepDist p (p.wrap (b.pos x i)) (p.wrap (b.pos x j)) := by
    have u := hs (vertex b p x i) (m i) (vertex b p x j) (m j)
      ((labels_injective (p := p) (b := b) (y := x) hcard).ne ne)
    unfold vertex at u
    exact u
  rw [← central p U b x,← Nat.cast_add]
  unfold planeSum
  apply rank_all (ι := Labels b) h hp r hd ht (b.pos x) (copyAt b p x v)
  · exact sp
  · exact fun i k => wrap_add p (b.pos x k) (v i k)
  · exact close_at le_rfl hx r ht hv hc
  · simp [Labels]

end Orient.Vib.Root
