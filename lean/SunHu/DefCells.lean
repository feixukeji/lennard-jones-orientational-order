import SunHu.DefAnnuli

/-! The first bound in (5.2). A cell labelling is allowed to use a
different codomain at each dyadic side. Only a local geometric bound on
the number of labels hit by one ball is needed. -/
open Real Finset SunHu.Nets
open scoped Classical
noncomputable section
namespace SunHu.Defect

def bits (s : ℝ) := ⌈log s / log 2⌉₊

theorem bits_big {s : ℝ} (h : 0 < s) : s ≤ (2:ℝ)^bits s := by
  rw [←log_le_log_iff h (by positivity), log_pow]
  exact (div_le_iff₀ (log_pos (by norm_num))).mp (Nat.le_ceil _)

theorem bits_le {s : ℝ} (h : 1 ≤ s) : (bits s:ℝ) ≤ 1+2*log s := by
  have l := log_nonneg h
  have b : 0 < log 2 := log_pos (by norm_num)
  have a := Nat.ceil_lt_add_one (div_nonneg l b.le)
  have k : log s / log 2 ≤ 2*log s := by
    rw [div_le_iff₀ b]
    nlinarith [log_two_gt_d9]
  unfold bits
  linarith

theorem blocks {f : ℕ → ℝ} {s n d : ℕ} :
    (∑ e ∈ range (s+n*d), f e) =
      (∑ e ∈ range s, f e) +
        ∑ i ∈ range n, ∑ l ∈ range d, f (s+i*d+l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,sum_range_add _ _ d,ih,sum_range_succ,add_assoc]

namespace Geometry
variable {α : Type*} [MetricSpace α] {κ : ℕ → Type*}
    (g : Geometry) {m : Marks α} {β : ℝ} {j : ℕ}

def stride := bits g.B + 8
def low (β : ℝ) := bits (g.R β 0)

theorem R_big (h : 1 ≤ β) (i : ℕ) : 1 ≤ g.R β i :=
  (one_le_pow₀ h).trans (Scale.lower (by linarith [g.growth]) _ _)

theorem scale_dyadic (h : 1 ≤ β) (i : ℕ) :
    g.R β i ≤ (2:ℝ)^(g.low β + i*g.stride) := by
  have b : g.B ≤ (2:ℝ)^g.stride :=
    (bits_big g.bpos).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  induction i with
  | zero =>
    rw [zero_mul,add_zero]
    exact bits_big (g.rp h 0)
  | succ i ih =>
    rw [g.next,Nat.succ_mul,←Nat.add_assoc,pow_add,mul_comm]
    exact mul_le_mul ih b g.bpos.le (by positivity)

theorem depth (h : 1 ≤ β) {n : ℕ} (b : (2:ℝ)^n ≤ 200*g.R β j) :
    n+1 ≤ g.low β + (j+1)*g.stride := by
  have d : 200 < (2:ℝ)^g.stride := by
    apply lt_of_lt_of_le (by norm_num : (200:ℝ)<2^8)
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)
  apply Nat.succ_le_of_lt
  by_contra! e
  have k := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) e
  rw [Nat.succ_mul,←Nat.add_assoc,pow_add] at k
  exact (k.trans b).not_gt (mul_comm (200:ℝ) _ ▸
    mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (g.scale_dyadic h j) d
      (by norm_num) (by positivity))

/-- Bounded separation gives a uniform bound Z on the buffer of one failure;
every remaining fixed point is a selected root. -/
def Fixed (β : ℝ) (m : Marks α) (K : Finset α) (Z : ℕ) :=
  (∀ y ∈ K, (∃ x ∈ m.failures, dist y x ≤ g.R β 0) ∨ ∃ a ∈ m.selected, a.2 = y) ∧
  (∃ buffer : α → Finset α, (∀ x ∈ m.failures, (buffer x).card ≤ Z) ∧
    K ⊆ m.failures.biUnion buffer ∪ m.selected.image Prod.snd)

theorem k_bound {K : Finset α} {Z : ℕ} (h : g.Fixed β m K Z) :
    (K.card:ℝ) ≤ (Z+1)*m.W := by
  obtain ⟨b,e,v⟩ := h.2
  have k : K.card ≤ m.failures.card * Z + m.selected.card := by
    apply (card_le_card v).trans
    apply (card_union_le _ _).trans
    apply Nat.add_le_add _ card_image_le
    apply card_biUnion_le.trans
    simpa using sum_le_sum e
  have l := (Nat.cast_le (α:=ℝ)).mpr k
  push_cast at l
  nlinarith [m.cardinal.1,Nat.cast_nonneg (α:=ℝ) Z,
    Nat.cast_nonneg (α:=ℝ) m.selected.card]

/-- A disc of radius (1+d)2ᵉ meets at most Z cells at the level e,
with the finest side strictly greater than 1/2. -/
def Grid (K : Finset α) (cell : ∀ e, α → κ e) (Z : ℕ) :=
  ∀ (e : ℕ) (x : α),
    ((K.filter (fun y => dist y x ≤ (1+g.d)*2^e)).image (cell e)).card ≤ Z

def cells (K : Finset α) (cell : ∀ e, α → κ e) (n : ℕ) :=
  ∑ e ∈ range (n+1), (((K.image (cell e)).card):ℝ)

theorem count_level {K : Finset α} {cell : ∀ e, α → κ e} {Z : ℕ}
    (h : 1 ≤ β) (st : g.Fixed β m K Z) (grid : g.Grid K cell Z) {i e : ℕ}
    (le : g.R β i ≤ 2^e) :
    (((K.image (cell e)).card):ℝ) ≤ Z*((g.net m β i).card:ℝ)+(m.waiting i).card := by
  let N := g.net m β i
  let Q := fun x => (K.filter (fun y => dist y x ≤ (1+g.d)*2^e)).image (cell e)
  have sub : K.image (cell e) ⊆ (N.biUnion Q) ∪
      ((m.waiting i).image (fun a => cell e a.2)) := by
    intro y hy
    obtain ⟨z,k,rfl⟩ := mem_image.mp hy
    have addLabel (x : α) (a : x ∈ m.active β g.B i) (d : dist z x ≤ g.R β i) :
        cell e z ∈ N.biUnion Q := by
      obtain ⟨v,t,b⟩ := (g.net_data m β i).2.2 _ a
      refine mem_biUnion.mpr ⟨v,t,mem_image.mpr ⟨z,mem_filter.mpr ⟨k,?_⟩,rfl⟩⟩
      linarith [dist_triangle z x v,mul_le_mul_of_nonneg_left le g.dpos.le]
    apply mem_union.mpr
    rcases st.1 z k with ⟨x,l,d⟩|⟨a,l,rfl⟩
    · exact Or.inl (addLabel _ (m.in_active.mpr (Or.inl l))
        (d.trans (g.increase h (Nat.zero_le _))))
    · rcases lt_or_ge i a.1 with v|v
      · exact Or.inr (mem_image.mpr ⟨a,mem_filter.mpr ⟨l,v⟩,rfl⟩)
      · exact Or.inl (addLabel _ (m.in_active.mpr (Or.inr ⟨a,l,Marks.installed g.growth h v,rfl⟩))
          (by rw [dist_self]; exact (g.rp h _).le))
  have k : (K.image (cell e)).card ≤ Z*N.card + (m.waiting i).card := by
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    apply Nat.add_le_add _ card_image_le
    apply card_biUnion_le.trans
    simpa [Q,mul_comm] using sum_le_sum (s:=N) (fun x _ => grid e x)
  exact_mod_cast k

theorem geometry_bound {K : Finset α} {cell : ∀ e, α → κ e} {Z n : ℕ}
    (h : 1 ≤ β) (st : g.Fixed β m K Z) (grid : g.Grid K cell Z)
    (present : (m.active β g.B j).Nonempty) (b : (2:ℝ)^n ≤ 200*g.R β j) :
    K.card + cells K cell n + m.W ≤
      80*(Z+1)*(1+log (g.R β 0)+log g.B)*(m.W+(g.usable m β j).card) := by
  let M (e : ℕ) : ℝ := (K.image (cell e)).card
  let N (i : ℕ) : ℝ := (g.net m β i).card
  let W (i : ℕ) : ℝ := (m.waiting i).card
  let U := m.W+(g.usable m β j).card
  have w := m.W_nonneg
  have a : m.W ≤ U := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have u : 0 ≤ U := w.trans a
  have early : (∑ l ∈ range (g.low β), M l) ≤ g.low β * (K.card:ℝ) := by
    have c (l) (_ : l ∈ range (g.low β)) : M l ≤ K.card := Nat.cast_le.mpr card_image_le
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum c
  have late (i : ℕ) (_ : i ∈ range (j+1)) :
      (∑ l ∈ range g.stride, M (g.low β + i*g.stride + l)) ≤
      g.stride * ((Z:ℝ)*N i + W i) := by
    have c (l) (_ : l ∈ range g.stride) :
        M (g.low β + i*g.stride + l) ≤ Z*N i+W i :=
      g.count_level (cell:=cell) (i:=i) h st grid ((g.scale_dyadic h i).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)))
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum c
  have d : cells K cell n ≤ (g.low β:ℝ) * K.card +
      g.stride * ((Z:ℝ)*(∑ i ∈ range (j+1), N i) + ∑ i ∈ range (j+1), W i) := by
    apply (sum_le_sum_of_subset_of_nonneg (f:=M)
      (range_mono (g.depth h b)) (fun _ _ _ => Nat.cast_nonneg _)).trans
    rw [blocks]
    apply add_le_add early
    have e := sum_le_sum late
    rw [←mul_sum,sum_add_distrib,←mul_sum] at e
    exact e
  have nbd : (∑ i ∈ range (j+1), N i) ≤ 3*U := by
    have q : (g.annuli m β j).card ≤ (g.usable m β j).card + m.selected.card := by
      unfold usable
      have p := card_sdiff_add_card_inter (g.annuli m β j) (g.delayed m β j)
      have t : (g.annuli m β j ∩ g.delayed m β j).card ≤ m.selected.card :=
        (card_le_card inter_subset_right).trans (g.delayed_count h m j)
      omega
    have y := (Nat.cast_le (α:=ℝ)).mpr q
    rw [Nat.cast_add] at y
    have k : (∑ i ∈ range (j+1), N i) ≤ 2*m.W + (g.annuli m β j).card :=
      (g.nets_bound h present).1
    unfold U at *
    linarith [m.cardinal.1, Nat.cast_nonneg (α:=ℝ) m.failures.card]
  let L := 1+log (g.R β 0)+log g.B
  have p := log_nonneg (g.R_big h 0)
  have l := log_nonneg (by linarith [g.growth] : 1 ≤ g.B)
  have big : 1 ≤ L := by unfold L; linarith
  have b₁ : 1+(g.low β:ℝ) ≤ 2*L := by unfold L low; linarith [bits_le (g.R_big h 0)]
  have b₂ : (g.stride:ℝ) ≤ 9*L := by
    unfold stride L
    rw [Nat.cast_add,Nat.cast_ofNat]
    linarith [bits_le (by linarith [g.growth] : 1 ≤ g.B)]
  have k : (K.card:ℝ) ≤ (Z+1)*U := (g.k_bound st).trans
    (mul_le_mul_of_nonneg_left a (by positivity))
  have count : ((Z:ℝ)*(∑ i ∈ range (j+1), N i) + ∑ i ∈ range (j+1), W i) ≤
      3*(Z+1)*U := by
    have cap : (∑ i ∈ range (j+1), W i) ≤ 2*m.W := m.wait_total _
    linarith [mul_le_mul_of_nonneg_left nbd (by positivity : 0 ≤ (Z:ℝ))]
  have l₀ := mul_le_mul b₁ k (by positivity : 0 ≤ (K.card:ℝ)) (by linarith)
  have l₁ := mul_le_mul_of_nonneg_left count (Nat.cast_nonneg (α:=ℝ) g.stride)
  have l₂ := mul_le_mul_of_nonneg_right b₂ (by positivity : 0 ≤ 3*((Z:ℝ)+1)*U)
  have q : m.W ≤ L*((Z:ℝ)+1)*U :=
    a.trans (le_mul_of_one_le_left u (one_le_mul_of_one_le_of_one_le big
      (by simp)))
  change _ ≤ 80*(Z+1)*L*U
  linarith

end Geometry
end SunHu.Defect
