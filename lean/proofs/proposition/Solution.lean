import Target

theorem Cells.card_root (g : Fin 3) (s : Animal37) :
    s ∈ animals37 g 0 ↔ ∃ r ∈ roots37 g, {r} = s := by
  simp [animals37]

theorem Cells.mem_succ (g : Fin 3) (k : ℕ) (s : Animal37) :
    s ∈ animals37 g (k + 1) ↔
      ∃ u ∈ animals37 g k, ∃ x ∈ u, ∃ y ∈ adj37 g x, y ∉ u ∧ insert y u = s := by
  simp only [animals37, addCell37, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨u, hu, y, ⟨⟨x, hx, hy⟩, hn⟩, e⟩
    exact ⟨u, hu, x, hx, y, hy, hn, e⟩
  · rintro ⟨u, hu, x, hx, y, hy, hn, e⟩
    exact ⟨u, hu, y, ⟨⟨x, hx, hy⟩, hn⟩, e⟩

/-- Every output of the growth procedure is connected, rooted and has the right size. -/
theorem Cells.sound (g : Fin 3) (k : ℕ) : ∀ s ∈ animals37 g k,
    s.card = k + 1 ∧ ∃ r ∈ roots37 g, conn37 g r s := by
  induction k with
  | zero =>
    intro s hs
    obtain ⟨r, hr, rfl⟩ := (Cells.card_root g s).mp hs
    refine ⟨by simp, r, hr, by simp, ?_⟩
    rintro u hu ⟨z, hz, hzu⟩
    rw [Finset.mem_singleton] at hz
    exact absurd (hz ▸ hu) hzu
  | succ k ih =>
    intro s hs
    obtain ⟨v, hv, x, hx, y, hy, hn, rfl⟩ := (Cells.mem_succ g k s).mp hs
    obtain ⟨hc, r, hr, hrv, hconn⟩ := ih v hv
    refine ⟨by rw [Finset.card_insert_of_notMem hn, hc], r, hr,
      Finset.mem_insert_of_mem hrv, ?_⟩
    rintro u hu ⟨z, hz, hzu⟩
    by_cases h : ∃ z ∈ v, z ∉ u
    · obtain ⟨a, ha, hau, b, hb, hbu, hab⟩ := hconn u hu h
      exact ⟨a, Finset.mem_insert_of_mem ha, hau, b, Finset.mem_insert_of_mem hb, hbu, hab⟩
    · have hall : ∀ w ∈ v, w ∈ u := fun w hw => by
        by_contra hwu
        exact h ⟨w, hw, hwu⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨x, Finset.mem_insert_of_mem hx, hall x hx, z,
          Finset.mem_insert_self _ _, hzu, hy⟩
      · exact absurd (hall z hz) hzu

/-- A connected rooted shape grows inside itself, one cell at a time. -/
theorem Cells.grow (g : Fin 3) (s : Animal37) (r : Pos37) (hr : r ∈ roots37 g)
    (hs : conn37 g r s) : ∀ j, j + 1 ≤ s.card →
      ∃ u ∈ animals37 g j, u ⊆ s ∧ r ∈ u ∧ u.card = j + 1 := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨{r}, (Cells.card_root g _).mpr ⟨r, hr, rfl⟩,
      Finset.singleton_subset_iff.mpr hs.1, Finset.mem_singleton_self r, by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨u, hu, hus, hru, hc⟩ := ih (by omega)
    have hex : ∃ z ∈ s, z ∉ u := by
      by_contra h
      have hsu : s ⊆ u := fun w hw => by
        by_contra hwu
        exact h ⟨w, hw, hwu⟩
      have := Finset.card_le_card hsu
      omega
    obtain ⟨x, _, hxu, y, hys, hyu, hy⟩ := hs.2 u hru hex
    exact ⟨insert y u, (Cells.mem_succ g j _).mpr ⟨u, hu, x, hxu, y, hy, hyu, rfl⟩,
      Finset.insert_subset hys hus, Finset.mem_insert_of_mem hru,
      by rw [Finset.card_insert_of_notMem hyu, hc]⟩

theorem Cells.animals_iff (g : Fin 3) (k : ℕ) (s : Animal37) :
    s ∈ animals37 g k ↔ s.card = k + 1 ∧ ∃ r ∈ roots37 g, conn37 g r s := by
  refine ⟨Cells.sound g k s, ?_⟩
  rintro ⟨hc, r, hr, hs⟩
  obtain ⟨u, hu, hus, _, huc⟩ := Cells.grow g s r hr hs k hc.ge
  exact Finset.eq_of_subset_of_card_le hus (by omega) ▸ hu

theorem Cells.shift_diff (r p : Pos37) : shift37 (diff37 r p) p = r := by
  obtain ⟨a, b, c⟩ := r
  obtain ⟨x, y, z⟩ := p
  simp [shift37, diff37]

theorem Cells.diff_shift (d p : Pos37) : diff37 (shift37 d p) p = d := by
  obtain ⟨a, b, c⟩ := d
  obtain ⟨x, y, z⟩ := p
  simp [shift37, diff37]

theorem Cells.placements_iff (g m : Fin 3) (s t : Animal37) :
    t ∈ placements37 g m s ↔ same37 g m s t := by
  simp only [placements37, same37, Finset.mem_biUnion]
  constructor
  · rintro ⟨a, ha, p, hp, ht⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hr, hd⟩ := Finset.mem_filter.mp hr
    exact ⟨⟨r, hr, Finset.mem_image.mpr ⟨p, hp, Cells.shift_diff r p⟩⟩, a, ha, _, hd, rfl⟩
  · rintro ⟨⟨r, hr, hrt⟩, a, ha, d, hd, rfl⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hrt
    refine ⟨a, ha, p, hp, Finset.mem_image.mpr ⟨shift37 d p, ?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨hr, by rw [Cells.diff_shift]; exact hd⟩
    · rw [Cells.diff_shift]

theorem wishpool_solution : wishpool_target_prop := by
  intro g m k
  refine ⟨Cells.animals_iff g k, Cells.placements_iff g m,
    (animals37 g k).image (placements37 g m), rfl, ?_⟩
  intro c
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨h1, h2⟩ := (Cells.animals_iff g k s).mp hs
    exact ⟨s, h1, h2, fun t => Cells.placements_iff g m s t⟩
  · rintro ⟨s, h1, h2, h⟩
    refine ⟨s, (Cells.animals_iff g k s).mpr ⟨h1, h2⟩, ?_⟩
    ext t
    rw [Cells.placements_iff, h]
