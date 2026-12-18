import ReceiverOrder

/-! Reducing the actual integer ring modulo a split auxiliary prime.
The two eigencharacters separate the entire residue ring, not only
the rank-one rational scalars. -/

noncomputable section
namespace DotsCurve.Center.Receiver.CM
open AstraSelmer
open scoped Classical
variable {A : Type} [CommRing A] {p q N T : ℕ} {m : ℚ} {χ : Quad ℚ}

/-- A split prime in actual order coordinates. -/
structure Split (A : Type) [CommRing A] (q : ℕ) where
  l : A →+* ZMod q
  r : A →+* ZMod q
  onto : ∀ x y : ZMod q, ∃ a, l a = x ∧ r a = y
  ker : ∀ a, l a = 0 → r a = 0 → (q : A) ∣ a

variable [hq : Fact q.Prime] {f : Form p N}

theorem residue_roots (f : Form p N) (h₂ : q ≠ 2) (hne : q ≠ p)
    (hp : p.Prime) (hs : IsSquare (-(p:ZMod q))) :
    ∃ x y : ZMod q, x ≠ y ∧ x^2+f.b*x+N*f.c=0 ∧ y^2+f.b*y+N*f.c=0 := by
  have h2 : (2:ZMod q) ≠ 0 := by
    have h := (CharP.cast_eq_zero_iff (ZMod q) q 2)
    rw [Nat.cast_two] at h
    exact fun h' => h₂ ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).mp (h.mp h'))
  have h0 : (p:ZMod q) ≠ 0 := fun h' => hne
    ((Nat.prime_dvd_prime_iff_eq hq.out hp).mp
      ((CharP.cast_eq_zero_iff (ZMod q) q p).mp h'))
  obtain ⟨s,hs⟩ := hs
  have hdis : (f.b : ZMod q)^2+p=4*N*f.c := by
    simpa using congrArg (Nat.castRingHom (ZMod q)) f.discr
  refine ⟨(s-f.b)/2,(-s-f.b)/2,?_,?_,?_⟩
  · intro h
    have he := (div_left_inj' h2).mp h
    have hs' : s=0 := (mul_eq_zero.mp (show 2*s=0 by
      linear_combination he)).resolve_left h2
    exact h0 (by simpa [hs'] using hs)
  · field_simp
    linear_combination -hs - hdis
  · field_simp
    linear_combination -hs - hdis

theorem paired (o : Oriented A f) {x y : ZMod q} (hne : x ≠ y)
    (hx : x^2+f.b*x+N*f.c=0) (hy : y^2+f.b*y+N*f.c=0) :
    ∃ e : Split A q, e.l o.root = x ∧ e.r o.root = y := by
  obtain ⟨l,hl⟩ := o.eval _ x hx
  obtain ⟨r,hr⟩ := o.eval _ y hy
  refine ⟨⟨l,r,?_,?_⟩,hl,hr⟩
  · intro s t
    let v := (s-t)/(x-y)
    obtain ⟨a,ha⟩ := ZMod.intCast_surjective (s-v*x)
    obtain ⟨b,hb⟩ := ZMod.intCast_surjective v
    refine ⟨(a:A)+b*o.root,?_,?_⟩
    · rw [map_add,map_mul,map_intCast,map_intCast,ha,hb,hl,sub_add_cancel]
    rw [map_add,map_mul,map_intCast,map_intCast,ha,hb,hr]
    have hv : v*(x-y) = s-t := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
    linear_combination -hv
  · intro z h₁ h₂
    obtain ⟨a,b,rfl⟩ := o.coords z
    rw [map_add,map_mul,map_intCast,map_intCast,hl] at h₁
    rw [map_add,map_mul,map_intCast,map_intCast,hr] at h₂
    have hb : (b:ZMod q) = 0 := (mul_eq_zero.mp (show (b:ZMod q)*(x-y) = 0 by
      linear_combination h₁ - h₂)).resolve_right (sub_ne_zero.mpr hne)
    have ha : (a:ZMod q) = 0 := by simpa [hb] using h₁
    have aux (i : ℤ) (hi : (i:ZMod q) = 0) : (q:A) ∣ i := by
      have hv := (CharP.intCast_eq_zero_iff (ZMod q) q i).mp hi
      simpa using map_dvd (Int.castRingHom A) hv
    exact dvd_add (aux a ha) (dvd_mul_of_dvd_left (aux b hb) _)

theorem split_aux [hp : Fact p.Prime] (o : Oriented A f) (h₂ : q ≠ 2)
    (hne : q ≠ p) (hs : IsSquare (-(p:ZMod q))) : Nonempty (Split A q) := by
  obtain ⟨x,y,hne,hx,hy⟩ := residue_roots f h₂ hne hp.out hs
  obtain ⟨e,-⟩ := paired o hne hx hy
  exact ⟨e⟩

theorem tested_aux [Fact p.Prime] (o : Oriented A f) (h₂ : q ≠ 2)
    (hT : q ≤ T) (c : CompanionData T m p χ) : Nonempty (Split A q) :=
  split_aux o h₂ (ne_of_lt (hT.trans_lt c.1))
    (simultaneous c _ hq.out.pos fun _ _ hd => (Nat.le_of_dvd hq.out.pos hd).trans hT)

end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.residue_roots
#print axioms DotsCurve.Center.Receiver.CM.paired
#print axioms DotsCurve.Center.Receiver.CM.tested_aux