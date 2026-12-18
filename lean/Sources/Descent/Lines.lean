import ReceiverIdeal

/-! All the neighbours, not just a formal collection of q+1 labels.
The fibre at infinity uses the second character. -/

noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical
variable {A : Type} [CommRing A] {q : ℕ} {I : Ideal A}
namespace Split
variable (e : Split A q)

def coord (I : Ideal A) (d : Option (ZMod q)) : I →+ ZMod q where
  toFun x := match d with
    | none => e.r x
    | some a => e.l x - a * e.r x
  map_zero' := by cases d <;> simp
  map_add' x y := by cases d <;> simp; ring

@[simp] theorem at_none (a : I) : e.coord I none a = e.r a := rfl
@[simp] theorem at_some (a : I) (d : ZMod q) :
    e.coord I (some d) a = e.l a - d * e.r a := rfl

theorem onto_coord (h : Clean I q) (d : Option (ZMod q)) :
    Function.Surjective (e.coord I d) := by
  intro z
  obtain ⟨x,hx,hy⟩ := e.pair_onto h z 0
  obtain ⟨y,-,hz⟩ := e.pair_onto h 0 z
  cases d with
  | none => exact ⟨y,hz⟩
  | some a => exact ⟨x,by simp [hx,hy]⟩

variable [hq : Fact q.Prime]

theorem separates (h : Clean I q) :
    Function.Injective (fun d => (e.coord I d).ker) := by
  rintro (_|a) (_|b) he <;> dsimp only at he
  · rfl
  · obtain ⟨x,hx,hy⟩ := e.pair_onto h b 1
    have he' : x ∈ (e.coord I none).ker := by
      rw [he]; simp [hx,hy]
    simp [hy] at he'
  · obtain ⟨x,hx,hy⟩ := e.pair_onto h a 1
    have he' : x ∈ (e.coord I none).ker := by
      rw [← he]; simp [hx,hy]
    simp [hy] at he'
  · obtain ⟨x,hx,hy⟩ := e.pair_onto h a 1
    have he' : x ∈ (e.coord I (some b)).ker := by
      rw [← he]; simp [hx,hy]
    simpa [hx,hy,sub_eq_zero] using he'

theorem two_coords (h : Clean I q) (g : I →+ ZMod q) :
    ∃ a b : ZMod q, ∀ x : I, g x = a * e.l x + b * e.r x := by
  obtain ⟨i,hi,hi'⟩ := e.pair_onto h 1 0
  obtain ⟨j,hj,hj'⟩ := e.pair_onto h 0 1
  refine ⟨g i,g j,?_⟩
  intro x
  let z := x - (e.l x).val • i - (e.r x).val • j
  have hl : e.l z = 0 := by
    simp [z,nsmul_eq_mul,hi,hj]
  have hr : e.r z = 0 := by
    simp [z,nsmul_eq_mul,hi',hj']
  obtain ⟨w,hw⟩ := e.pair_ker h z hl hr
  have hy := congrArg g hw
  simp [z,map_nsmul,nsmul_eq_mul] at hy
  linear_combination -hy

theorem total (h : Clean I q) (g : I →+ ZMod q) (hg : Function.Surjective g) :
    ∃ d, (e.coord I d).ker = g.ker := by
  obtain ⟨a,b,hg'⟩ := e.two_coords h g
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      obtain ⟨x,hx⟩ := hg 1
      intro hb
      simp [hg',ha,hb] at hx
    exact ⟨none,by ext x; simp [hg',ha,hb]⟩
  refine ⟨some (-(b/a)),?_⟩
  ext x
  have he : a * e.coord I (some (-(b/a))) x = g x := by
    rw [at_some,hg']
    field_simp
    ring
  rw [AddMonoidHom.mem_ker,AddMonoidHom.mem_ker,← he]
  simp [ha]

abbrev Neighbour (I : Ideal A) (q : ℕ) :=
  {H : AddSubgroup I // Nonempty ((I ⧸ H) ≃+ ZMod q)}

def lines (h : Clean I q) : Option (ZMod q) ≃ Neighbour I q :=
  Equiv.ofBijective
    (fun d => ⟨(e.coord I d).ker,⟨QuotientAddGroup.quotientKerEquivOfSurjective _
      (e.onto_coord h d)⟩⟩) (by
    constructor
    · exact fun _ _ he => e.separates h (congrArg Subtype.val he)
    · rintro ⟨H,⟨f⟩⟩
      let g := f.toAddMonoidHom.comp (QuotientAddGroup.mk' H)
      obtain ⟨d,hd⟩ := e.total h g (f.surjective.comp (QuotientAddGroup.mk'_surjective H))
      refine ⟨d,Subtype.ext (hd.trans ?_)⟩
      ext x
      simp [g])

include e in
theorem neighbour_count (h : Clean I q) : Nat.card (Neighbour I q) = q+1 := by
  rw [← Nat.card_congr (e.lines h),Nat.card_eq_fintype_card,Fintype.card_option,ZMod.card]

end Split
end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.Split.two_coords
#print axioms DotsCurve.Center.Receiver.CM.Split.lines
#print axioms DotsCurve.Center.Receiver.CM.Split.neighbour_count