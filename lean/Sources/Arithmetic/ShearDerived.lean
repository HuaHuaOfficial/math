import AstraShearPowers

/-! Every term of the derived series of each finite-index subgroup
    contains an element of infinite order on the 2-primary points. -/
set_option autoImplicit false
namespace G5.AstraShear
open scoped commutatorElement
variable {M G : Type*} [AddCommGroup M] [Group G] {p q : M}
variable {ρ : G →* End M} {g h : G}

theorem lifts (f : Frame p q) (r : ℕ) : ∃ x : M, (2^r : ℕ) • x=p := by
  induction r with
  | zero => exact ⟨p,by simp⟩
  | succ r ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨x,hx⟩ := f.half y
    exact ⟨x,by rw [pow_succ,← smul_smul,two_smul,hx,hy]⟩

theorem moves (f : Frame p q) (hg : Shear ρ p q g) :
    ∃ (k : ℕ) (x : M), (2^k:ℕ) • x=0 ∧ ρ g x≠x := by
  obtain ⟨r,F,-,hg,S,hS,hp,-⟩ := hg
  obtain ⟨x,hx⟩ := lifts f r
  refine ⟨r+1,x,by rw [pow_succ',← smul_smul,hx,two_smul,f.p2],?_⟩
  rw [hg,add_eval,AddMonoid.End.one_apply,scale_apply,← map_nsmul,hx,hp]
  intro he
  have ht : q+S p=0 := add_left_cancel (he.trans (add_zero x).symm)
  rcases hS with rfl|rfl
  · exact f.qn (by simpa using ht)
  · rw [AddMonoid.End.one_apply] at ht
    exact f.ne (add_right_cancel (f.p2.trans ht.symm))

theorem word_in {H : Subgroup G} (hg : g ∈ H) (hh : h ∈ H) :
    word g (word g h) ∈ ⁅H,H⁆ := by
  have hc : word g h ∈ H := H.mul_mem (H.mul_mem hg hh) (H.inv_mem (H.mul_mem hh hg))
  have he (a b : G) : word a b = ⁅a,b⁆ := by
    rw [word,commutatorElement_def,mul_inv_rev,mul_assoc (a*b)]
  rw [he g (word _ _)]
  exact Subgroup.commutator_mem_commutator hg hc

theorem derived (f : Frame p q) (hfix : FixedTwo ρ) (hg : Shear ρ p q g)
    (hh : Shear ρ q p h) (n : ℕ) :
    ∃ g h : G, g ∈ Subgroup.derivedSeries G n ∧ h ∈ Subgroup.derivedSeries G n ∧
      Shear ρ p q g ∧ Shear ρ q p h := by
  induction n with
  | zero => exact ⟨g,h,Subgroup.mem_top _,Subgroup.mem_top _,hg,hh⟩
  | succ n ih =>
    obtain ⟨a,b,ha,hb,ha',hb'⟩ := ih
    exact ⟨_,_,word_in ha hb,word_in hb ha,reproduce f hfix ha' hb',reproduce f.swap hfix hb' ha'⟩

theorem deep (f : Frame p q) (hfix : FixedTwo ρ) (hg : Shear ρ p q g)
    (hh : Shear ρ q p h) (H : Subgroup G) [H.FiniteIndex] (n : ℕ) :
    ∃ z ∈ Subgroup.derivedSeries H n, ∀ b : ℕ, 0<b → ∃ (k : ℕ) (x : M),
      (2^k:ℕ) • x=0 ∧ ρ ((z : G)^b) x≠x := by
  have hi : H.index≠0 := Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨i,hi',-,hgi⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi g
  obtain ⟨j,hj',-,hhj⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi h
  have hfix' : FixedTwo (ρ.comp H.subtype) := fun z => hfix (z : G)
  have hg' : Shear (ρ.comp H.subtype) p q ⟨g^i,hgi⟩ := positive_power f hfix hg hi'
  have hh' : Shear (ρ.comp H.subtype) q p ⟨h^j,hhj⟩ := positive_power f.swap hfix hh hj'
  obtain ⟨z,_,hz,-,ha,-⟩ := derived f hfix' hg' hh' n
  refine ⟨z,hz,?_⟩
  intro b hb
  have hz' : Shear ρ p q (z : G) := ha
  exact moves f (positive_power f hfix hz' hb)

end G5.AstraShear
#print axioms G5.AstraShear.deep

