import Target

private def shiftRight (w : ℕ) : SquareTile ↪ SquareTile where
  toFun t := { t with left := t.left + w }
  inj' := by
    rintro ⟨l, b, s⟩ ⟨l', b', s'⟩ heq
    cases SquareTile.mk.inj heq with
    | intro hl hs =>
      obtain ⟨hb, hside⟩ := hs
      have he : l = l' := add_right_cancel hl
      exact SquareTile.mk.injEq .. |>.mpr ⟨he, hb, hside⟩

private theorem append_tiling {allow : ℕ → Prop} {h u v : ℕ}
    (hu : SquareTileable allow h u) (hv : SquareTileable allow h v) :
    SquareTileable allow h (u + v) := by
  classical
  obtain ⟨A, hA, hallowA⟩ := hu
  obtain ⟨B, hB, hallowB⟩ := hv
  let S := A ∪ B.map (shiftRight u)
  have memS (t : SquareTile) : t ∈ S ↔ t ∈ A ∨ ∃ b ∈ B, shiftRight u b = t := by
    simp [S]
  have shifted (b : SquareTile) (x y : ℝ) :
      (shiftRight u b).covers x y ↔ b.covers (x - u) y := by
    change
      (b.left + u ≤ x ∧ x < b.left + u + b.side ∧ b.bottom ≤ y ∧ y < b.bottom + b.side) ↔
        (b.left ≤ x - u ∧ x - u < b.left + b.side ∧ b.bottom ≤ y ∧ y < b.bottom + b.side)
    constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
      exact ⟨by linarith, by linarith, h₃, h₄⟩
  refine ⟨S, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    rw [memS] at ht
    obtain ht | ⟨b, hb, rfl⟩ := ht
    · obtain ⟨hs, hl, hf, hw, hh⟩ := hA.1 t ht
      exact ⟨hs, hl, hf, hw.trans (by exact_mod_cast Nat.le_add_right u v), hh⟩
    · obtain ⟨hs, hl, hf, hw, hh⟩ := hB.1 b hb
      change 0 < b.side ∧ 0 ≤ b.left + u ∧ 0 ≤ b.bottom ∧
        b.left + u + b.side ≤ ((u + v : ℕ) : ℝ) ∧ b.bottom + b.side ≤ h
      rw [Nat.cast_add]
      exact ⟨hs, by positivity, hf, by linarith, hh⟩
  · intro x y hx hxw hy hyh
    rw [Nat.cast_add] at hxw
    by_cases hxu : x < (u : ℝ)
    · obtain ⟨a, ⟨ha, hac⟩, hunique⟩ := hA.2 x y hx hxu hy hyh
      refine ⟨a, ⟨(memS a).2 (Or.inl ha), hac⟩, ?_⟩
      rintro t ⟨ht, htc⟩
      obtain ht | ⟨b, hb, rfl⟩ := (memS t).1 ht
      · exact hunique t ⟨ht, htc⟩
      · have hbLeft := (hB.1 b hb).2.1
        have hxLeft := ((shifted b x y).1 htc).1
        exfalso
        linarith
    · have hxu' : (u : ℝ) ≤ x := le_of_not_gt hxu
      obtain ⟨b, ⟨hb, hbc⟩, hunique⟩ :=
        hB.2 (x - u) y (by linarith) (by linarith) hy hyh
      refine ⟨shiftRight u b, ⟨(memS _).2 (Or.inr ⟨b, hb, rfl⟩),
        (shifted b x y).2 hbc⟩, ?_⟩
      rintro t ⟨ht, htc⟩
      obtain ht | ⟨b', hb', rfl⟩ := (memS t).1 ht
      · have hw := (hA.1 t ht).2.2.2.1
        have hxRight := htc.2.1
        exfalso
        linarith
      · exact congrArg (shiftRight u) (hunique b' ⟨hb', (shifted b' x y).1 htc⟩)
  · intro t ht
    obtain ht | ⟨b, hb, rfl⟩ := (memS t).1 ht
    · exact hallowA t ht
    · exact hallowB b hb

private theorem one_column {allow : ℕ → Prop} (k q : ℕ) (hk : 0 < k)
    (hallow : allow k) : SquareTileable allow (q * k) k := by
  classical
  let t (i : ℕ) : SquareTile := ⟨0, (i : ℝ) * k, k⟩
  let tiles := (Finset.range q).image t
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have ht (a : SquareTile) : a ∈ tiles ↔ ∃ i : ℕ, i < q ∧ t i = a := by
    simp [tiles]
  refine ⟨tiles, ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := (ht a).1 ha
    have hiq : ((i : ℝ) + 1) ≤ q := by exact_mod_cast hi
    refine ⟨hk, by simp [t], by simp [t]; positivity, by simp [t], ?_⟩
    simpa [t, Nat.cast_mul, add_mul] using mul_le_mul_of_nonneg_right hiq hkR.le
  · intro x y hx hxk hy hyq
    rw [Nat.cast_mul] at hyq
    have hyScaled : 0 ≤ y / (k : ℝ) := div_nonneg hy hkR.le
    let i := ⌊y / (k : ℝ)⌋₊
    have hil : (i : ℝ) ≤ y / k := Nat.floor_le hyScaled
    have hir : y / (k : ℝ) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hyLower : (i : ℝ) * k ≤ y := (le_div_iff₀ hkR).1 hil
    have hyUpper : y < ((i : ℝ) + 1) * k := (div_lt_iff₀ hkR).1 hir
    have hiq : i < q := by
      exact_mod_cast (lt_of_mul_lt_mul_right (hyLower.trans_lt hyq) hkR.le)
    refine ⟨t i, ⟨(ht _).2 ⟨i, hiq, rfl⟩, ?_⟩, ?_⟩
    · have hyUpper' : y < (i : ℝ) * k + k := by simpa [add_mul] using hyUpper
      simpa [t, SquareTile.covers] using And.intro hx (And.intro hxk (And.intro hyLower hyUpper'))
    · rintro a ⟨ha, hac⟩
      obtain ⟨j, hj, rfl⟩ := (ht a).1 ha
      have hjLower : (j : ℝ) * k ≤ y := hac.2.2.1
      have hjUpper' : y < (j : ℝ) * k + k := hac.2.2.2
      have hjUpper : y < ((j : ℝ) + 1) * k := by simpa [add_mul] using hjUpper'
      have hji : j = i := by
        rcases lt_trichotomy j i with hjlt | heq | hjgt
        · have hs : ((j : ℝ) + 1) ≤ i := by exact_mod_cast hjlt
          have hm := mul_le_mul_of_nonneg_right hs hkR.le
          linarith
        · exact heq
        · have hs : ((i : ℝ) + 1) ≤ j := by exact_mod_cast hjgt
          have hm := mul_le_mul_of_nonneg_right hs hkR.le
          linarith
      rw [hji]
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := (ht a).1 ha
    exact hallow

theorem wishpool_solution : wishpool_target_prop := by
  let allow : ℕ → Prop := fun s => s = 2 ∨ s = 3
  have widthTwo : SquareTileable allow 6 2 := one_column 2 3 (by decide) (Or.inl rfl)
  have widthThree : SquareTileable allow 6 3 := one_column 3 2 (by decide) (Or.inr rfl)
  have widthZero : SquareTileable allow 6 0 := by
    refine ⟨∅, ⟨by simp, ?_⟩, by simp⟩
    intro x y hx hx0 _ _
    norm_num at hx0
    exact (not_lt_of_ge hx hx0).elim
  have evenWidths (q : ℕ) : SquareTileable allow 6 (q * 2) := by
    induction q with
    | zero => exact widthZero
    | succ q ih => simpa [Nat.succ_mul] using append_tiling ih widthTwo
  intro n hn
  by_cases heven : n % 2 = 0
  · have he : (n / 2) * 2 = n := by omega
    simpa [he] using evenWidths (n / 2)
  · have ho : ((n - 3) / 2) * 2 + 3 = n := by omega
    simpa [ho] using append_tiling (evenWidths ((n - 3) / 2)) widthThree
