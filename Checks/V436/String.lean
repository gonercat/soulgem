open String String.Slice String.Slice.Pattern

namespace V436

@[implicit_reducible]
noncomputable def List.utf8Encode (l : List Char) : ByteArray :=
  l.flatMap String.utf8EncodeChar |>.toByteArray

noncomputable def String.toList (s : String) : List Char :=
  (String.Internal.toArray s).toList

def String.Slice.pos! (s : Slice) (off : String.Pos.Raw) : s.Pos :=
  if h : off.isValidForSlice s then
    s.pos off (Pos.Raw.isValidForSlice_eq_true_iff.1 h)
  else
    panicWithPosWithDecl "Init.Data.String.Basic" "String.Slice.pos!" 1586 4
      "Offset is not at a valid UTF-8 character boundary"

namespace String.Slice.Pattern.Internal

@[extern "lean_string_memcmp"]
def memcmpStr (lhs rhs : @& String) (lstart : @& String.Pos.Raw) (rstart : @& String.Pos.Raw)
    (len : @& String.Pos.Raw) (h1 : len.offsetBy lstart ≤ lhs.rawEndPos)
    (h2 : len.offsetBy rstart ≤ rhs.rawEndPos) : Bool :=
  go 0
where
  go (curr : String.Pos.Raw) : Bool :=
    if h : curr < len then
      have hl := by
        simp [Pos.Raw.le_iff, Pos.Raw.lt_iff] at h h1 ⊢
        omega
      have hr := by
        simp [Pos.Raw.le_iff, Pos.Raw.lt_iff] at h h2 ⊢
        omega
      if @BEq.beq _ instBEqOfDecidableEq (lhs.getUTF8Byte (curr.offsetBy lstart) hl)
          (rhs.getUTF8Byte (curr.offsetBy rstart) hr) then
        go curr.inc
      else
        false
    else
      true
  termination_by len.byteIdx - curr.byteIdx
  decreasing_by
    simp [Pos.Raw.lt_iff] at h ⊢
    omega

@[inline]
def memcmpSlice (lhs rhs : Slice) (lstart : String.Pos.Raw) (rstart : String.Pos.Raw)
    (len : String.Pos.Raw) (h1 : len.offsetBy lstart ≤ lhs.rawEndPos)
    (h2 : len.offsetBy rstart ≤ rhs.rawEndPos) : Bool :=
  memcmpStr
    lhs.str
    rhs.str
    (lstart.offsetBy lhs.startInclusive.offset)
    (rstart.offsetBy rhs.startInclusive.offset)
    len
    (by
      have := lhs.startInclusive_le_endExclusive
      have := lhs.endExclusive.isValid.le_utf8ByteSize
      simp [String.Pos.le_iff, Pos.Raw.le_iff, Slice.utf8ByteSize_eq,
        -String.Pos.byteIdx_offset_le_utf8ByteSize] at *
      omega)
    (by
      have := rhs.startInclusive_le_endExclusive
      have := rhs.endExclusive.isValid.le_utf8ByteSize
      simp [String.Pos.le_iff, Pos.Raw.le_iff, Slice.utf8ByteSize_eq,
        -String.Pos.byteIdx_offset_le_utf8ByteSize] at *
      omega)

theorem memcmpStr.go_eq (lhs rhs : String) (ls rs len : Pos.Raw) (h1 : len.offsetBy ls ≤ lhs.rawEndPos)
    (h2 : len.offsetBy rs ≤ rhs.rawEndPos) (curr : Pos.Raw) :
    memcmpStr.go lhs rhs ls rs len h1 h2 curr =
      (compare (lhs.toByteArray.extract (ls.byteIdx + curr.byteIdx) (ls.byteIdx + len.byteIdx))
        (rhs.toByteArray.extract (rs.byteIdx + curr.byteIdx) (rs.byteIdx + len.byteIdx)) == .eq) := by
  have h1' := h1; have h2' := h2
  simp only [Pos.Raw.le_iff, String.byteIdx_rawEndPos, Pos.Raw.byteIdx_offsetBy] at h1' h2'
  fun_induction memcmpStr.go lhs rhs ls rs len h1 h2 curr with
  | case1 p hp hl hr heq ih =>
    simp only [Pos.Raw.lt_iff] at hp
    rw [getUTF8Byte_eq_getElem, getUTF8Byte_eq_getElem, beq_iff_eq] at heq
    simp only [Pos.Raw.byteIdx_offsetBy] at heq
    rw [ByteArray.compare_extract_extract_of_lt (by omega) (by simp; omega) (by omega) (by simp; omega)]
    rw [ih]
    simp only [heq, Std.compare_self, Pos.Raw.byteIdx_inc, Nat.add_assoc]
    rfl
  | case2 p hp hl hr heq =>
    simp only [Pos.Raw.lt_iff] at hp
    rw [getUTF8Byte_eq_getElem, getUTF8Byte_eq_getElem, beq_iff_eq] at heq
    simp only [Pos.Raw.byteIdx_offsetBy] at heq
    rw [ByteArray.compare_extract_extract_of_lt (by omega) (by simp; omega) (by omega) (by simp; omega)]
    have hne : compare lhs.toByteArray[ls.byteIdx + p.byteIdx] rhs.toByteArray[rs.byteIdx + p.byteIdx] ≠ .eq :=
      fun h => heq (Std.compare_eq_eq_iff_eq.1 h)
    revert hne
    cases compare lhs.toByteArray[ls.byteIdx + p.byteIdx] rhs.toByteArray[rs.byteIdx + p.byteIdx] <;> simp [Ordering.then]
  | case3 p hp =>
    simp only [Pos.Raw.lt_iff] at hp
    rw [ByteArray.extract_eq_empty_iff.2, ByteArray.extract_eq_empty_iff.2, Std.compare_self]
    · rfl
    all_goals simp; omega

end String.Slice.Pattern.Internal

namespace String.Slice.Pattern.ForwardSliceSearcher

@[inline]
def startsWith (pat : Slice) (s : Slice) : Bool :=
  if h : pat.utf8ByteSize ≤ s.utf8ByteSize then
    have hs := by
      simp [Pos.Raw.le_iff] at h ⊢
      omega
    have hp := by simp
    Internal.memcmpSlice s pat s.startPos.offset pat.startPos.offset pat.rawEndPos hs hp
  else
    false

end String.Slice.Pattern.ForwardSliceSearcher

theorem List.utf8Encode.eq436 : @V436.List.utf8Encode = @_root_.List.utf8Encode := by
  funext l; simp only [V436.List.utf8Encode, _root_.List.utf8Encode_eq_toByteArray]

theorem String.toList.eq436 : @V436.String.toList = @_root_.String.toList := by
  funext s; simp [V436.String.toList, _root_.String.toList]

theorem String.Slice.pos!.eq436 : @V436.String.Slice.pos! = @_root_.String.Slice.pos! := by
  funext s off; rfl

theorem String.Slice.Pattern.ForwardSliceSearcher.startsWith.eq436 :
    @V436.String.Slice.Pattern.ForwardSliceSearcher.startsWith =
      @_root_.String.Slice.Pattern.ForwardSliceSearcher.startsWith := by
  funext pat s
  unfold V436.String.Slice.Pattern.ForwardSliceSearcher.startsWith
    _root_.String.Slice.Pattern.ForwardSliceSearcher.startsWith
  split
  · unfold V436.String.Slice.Pattern.Internal.memcmpSlice V436.String.Slice.Pattern.Internal.memcmpStr
      _root_.String.Slice.Pattern.Internal.memcmpSlice
    rw [V436.String.Slice.Pattern.Internal.memcmpStr.go_eq]
    apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, Std.compare_eq_eq_iff_eq, _root_.String.Slice.Pattern.Internal.memcmpStr_eq_true_iff]
    simp [Slice.byteIdx_rawEndPos]
  · rfl

end V436
