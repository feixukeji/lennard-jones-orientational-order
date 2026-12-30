import LJ.Num.Delta

/-!
# The certificate from the outcome of the checkers

No data here: the checkers' outcomes are hypotheses (they are established by `native_decide`
in `LJ/Cert/`).
-/

open Set

namespace LJCheck

open OAI.SharpPlanar (Node X residues)
open LJ (data1 data2 Hf T1 T2 sys rhs)

attribute [local irreducible] mkA6 kappaR zetaR memo mkCtx mkEnv

set_option linter.unusedSectionVars false

section generic

variable [LJ.Pot] [PotB] [PotOk]

/-- The three groups of node cells. -/
def nodesA : List ℕ := (List.range 15).map nodeNat
def nodesB : List ℕ := (List.range' 15 15).map nodeNat
def nodesC : List ℕ := (List.range' 30 15).map nodeNat

lemma nodes_valid (l : List ℕ) : ∀ m ∈ l.map nodeNat, 0 < m ∧ m % 12 ∈ residues := by
  intro m hm
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
  exact nodeNat_isNode k

/-- The outcomes of the cell checkers on one side. -/
structure Cover (qs rs : String) (side first : ℕ) : Prop where
  a : cellChunk qs rs side first nodesA 120832 = true
  b : cellChunk qs rs side 120832 nodesB 247808 = true
  c : cellChunk qs rs side 247808 nodesC 366592 = true

lemma chunk_sound {qs rs : String} {side prev stop : ℕ} {l : List ℕ}
    (ok : EnvOk (parseQuad qs) (parseRef rs))
    (h : cellChunk qs rs side prev (l.map nodeNat) stop = true) {x1 x2 : X}
    (hx : Close (parseRef rs) x1 x2) (hsys : sys (x1, x2) = rhs) {s : ℝ}
    (hs : s ∈ Icc ((prev : ℝ) / 4096) ((stop : ℝ) / 4096)) (hne : ∀ n : Node, s ≠ (n.val : ℝ)) :
    0 < Fs side x1 x2 0 s := by
  unfold cellChunk at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  exact checkCover_sound ok hx hsys _ _ _ (nodes_valid l) h.2 s hs hne

lemma cover_sound {qs rs : String} {side first : ℕ} (ok : EnvOk (parseQuad qs) (parseRef rs))
    (h : Cover qs rs side first) {x1 x2 : X} (hx : Close (parseRef rs) x1 x2)
    (hsys : sys (x1, x2) = rhs) {s : ℝ} (h1 : (first : ℝ) / 4096 ≤ s) (h2 : s ≤ 179 / 2)
    (hne : ∀ n : Node, s ≠ (n.val : ℝ)) : 0 < Fs side x1 x2 0 s := by
  rcases le_or_gt s (((120832 : ℕ) : ℝ) / 4096) with c1 | c1
  · exact chunk_sound ok h.a hx hsys ⟨h1, c1⟩ hne
  rcases le_or_gt s (((247808 : ℕ) : ℝ) / 4096) with c2 | c2
  · exact chunk_sound ok h.b hx hsys ⟨c1.le, c2⟩ hne
  · refine chunk_sound ok h.c hx hsys ⟨c2.le, ?_⟩ hne
    have e : ((366592 : ℕ) : ℝ) / 4096 = 179 / 2 := by norm_num
    rw [e]; exact h2

/-- The certificate from the checks, for any potential in the class `LJ.Pot`; the behaviour at the
dual origin is a hypothesis. -/
theorem certificate_core (qs rs : String) {Ap Am : Fv →ₗ[ℝ] Fv} (hA : BlockOk Ap Am)
    (hquad : checkQuad qs = true) (hres : checkRes qs rs = true)
    (hP : checkP qs = true) (htail : checkTail rs = true)
    (h0 : Cover qs rs 0 512) (h1 : Cover qs rs 1 16)
    (hdual : ∀ x1 x2 : X, Close (parseRef rs) x1 x2 → sys (x1, x2) = rhs →
      ∀ y : ℝ, 0 < y → y ≤ 1 / 256 → T2 y < Hf (data2 x2) (data1 x1) y) : LJ.Certificate := by
  unfold checkRes at hres
  dsimp only at hres
  simp only [Bool.and_eq_true, decide_eq_true_iff] at hres
  obtain ⟨⟨⟨⟨hctx, href⟩, hqr⟩, hr0⟩, hr1⟩ := hres
  have ok := envOk_of_check qs rs hquad hctx href
  have hqr' : ∀ k < 12, (qR k).pos = true := allUpto_spec hqr
  unfold checkP at hP
  dsimp only at hP
  simp only [Bool.and_eq_true] at hP
  have hPc : checkPCore (mkEnv (parseQuad qs) (parseRef rs)).X = true := by
    rw [mkEnv_X]; exact hP.2
  unfold checkTail at htail
  simp only [Bool.and_eq_true] at htail
  have htl := htail.1
  have close : ∀ x1 x2 : X, sys (x1, x2) = rhs → Close (parseRef rs) x1 x2 :=
    fun x1 x2 h => close_of_checks ok hqr' hr0 hr1 hA h
  refine ⟨sys_bijective_of_blockOk hA, ?_, ?_⟩
  · intro x1 x2 hsys s hs hne
    have hx := close x1 x2 hsys
    rcases le_or_gt s (1 / 8) with c1 | c1
    · exact direct_origin ok hx hs c1
    have key : 0 < Fs 0 x1 x2 0 s := by
      rcases le_or_gt s (179 / 2) with c2 | c2
      · refine cover_sound ok h0 hx hsys ?_ c2 hne
        have e : ((512 : ℕ) : ℝ) / 4096 = 1 / 8 := by norm_num
        rw [e]; exact c1.le
      · exact far_pos ok hPc htl hx hsys 0 (Or.inl rfl) c2.le hne
    rw [Fs_zero_direct x1 x2 hs] at key
    linarith
  · intro x1 x2 hsys y hy hne
    have hx := close x1 x2 hsys
    rcases le_or_gt y (1 / 256) with c1 | c1
    · exact hdual x1 x2 hx hsys y hy c1
    have key : 0 < Fs 1 x1 x2 0 y := by
      rcases le_or_gt y (179 / 2) with c2 | c2
      · refine cover_sound ok h1 hx hsys ?_ c2 hne
        have e : ((16 : ℕ) : ℝ) / 4096 = 1 / 256 := by norm_num
        rw [e]; exact c1.le
      · exact far_pos ok hPc htl hx hsys 1 (Or.inr rfl) c2.le hne
    rw [Fs_zero_dual x1 x2 hy] at key
    linarith

end generic

/-- The `(12,6)` potential. -/
theorem certificate_of_checks (qs rs inv : String)
    (hquad : checkQuad qs = true) (hblock : checkBlock qs inv = true)
    (hres : checkRes qs rs = true) (horigin : originCheck qs rs = true)
    (hP : checkP qs = true) (htail : checkTail rs = true)
    (h0 : Cover qs rs 0 512) (h1 : Cover qs rs 1 16) : LJ.Certificate := by
  obtain ⟨Ap, Am, hA⟩ := blockOk_of_check qs inv hquad hblock
  unfold originCheck at horigin
  dsimp only at horigin
  simp only [Bool.and_eq_true] at horigin
  have ok := envOk_of_check qs rs hquad horigin.1.1 horigin.1.2
  exact certificate_core qs rs hA hquad hres hP htail h0 h1 fun x1 x2 hx hsys y hy hy1 =>
    dual_origin ok horigin.2 hx (F2_zero hsys) hy hy1

end LJCheck
