-- noon 0.8.0 certificate for tiny.noon
-- The concrete syntax of a per-app certificate module, on a hand-written program.
import Noon
open Noon

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def names : Names := [
  [[105, 100], [101, 110, 116, 105, 116, 121, 95, 105, 100], [95, 115, 99, 111, 112, 101], [117, 115, 101, 114], [100, 111, 99], [112, 105, 110, 110, 101, 100], [101, 109, 97, 105, 108], [116, 105, 116, 108, 101], [111, 119, 110, 101, 114], [114, 101, 97, 100, 95, 111, 107], [111, 107], [104, 97, 115, 95, 80, 105, 110, 110, 101, 100], [98, 121, 95, 111, 119, 110, 101, 114]]]

def schema : Schema := {
  idCol := 0
  entityIdCol := 1
  scopeCol := 2
  tables := [
    { name := 4, kind := .entity none, server := false,
      cols := [⟨7, .text, true, false, false⟩, ⟨8, .ref 3, true, false, false⟩],
      indexes := [⟨12, false, [8]⟩] },
    { name := 3, kind := .entity none, server := false,
      cols := [⟨6, .text, true, false, false⟩], indexes := [] },
    { name := 5, kind := .tag 4, server := false, cols := [], indexes := [] }]
  authUser := some 3
  consts := [] }

def ddl : Bytes := renderDDL names schema

def rules : Rules := [
  ⟨4, [⟨.allow, [.read, .update], .viewer, some (.cmp .eq (.col 0 8) .viewerId)⟩]⟩,
  ⟨3, [⟨.allow, [.read], .viewer, some (.cmp .eq (.col 0 0) .viewerId)⟩]⟩]

def s0 : StmtEntry := {
  stmt := .viewer { user := 3, idCol := 0, cols := [0, 6], extra := [(.cmp (.subj 0) .eq .viewer, 9)], wire := [0, 1] }
  text := b!"SELECT u.\"id\", u.\"email\", s.created_at, s.expires_at, (u.\"id\" = u.\"id\") AS read_ok FROM noon_sessions AS s JOIN \"user\" AS u ON u.\"id\" = s.user_id WHERE s.token_hash = ?"
  labels := [.question ⟨3, .read, false⟩]
  join := none
  policyOf := [] }

def s1 : StmtEntry := {
  stmt := .tx .beginDeferred
  text := [66, 69, 71, 73, 78, 32, 68, 69, 70, 69, 82, 82, 69, 68]
  labels := []
  join := none
  policyOf := [] }

def s2 : StmtEntry := {
  stmt := .tx .commit
  text := [67, 79, 77, 77, 73, 84]
  labels := []
  join := none
  policyOf := [] }

def s3 : StmtEntry := {
  stmt := .guard 4 0 (.and .viewerPresent (.cmp (.subj 8) .eq .viewer)) 10
  text := b!"SELECT EXISTS (SELECT 1 FROM \"doc\" AS t WHERE t.\"id\" = ? AND ? IS NOT NULL AND t.\"owner\" = ?) AS ok"
  labels := [.question ⟨4, .read, false⟩]
  join := none
  policyOf := [] }

def s4 : StmtEntry := {
  stmt := .select {
      projs := [.col 0 0, .col 0 7, .present 1 1 0 .tt 11]
      source := some ⟨4, some .t⟩
      joins := [⟨true, 5, .tag 5, 1, 0, 0⟩]
      subj := 0
      locals := []
      wheres := [.policy (.and .viewerPresent (.cmp (.subj 8) .eq .viewer))]
      order := [⟨0, 0, true, false, none⟩]
      limit := none
      offset := none
      wire := [0, 1, 2] }
  text := b!"SELECT t.\"id\", t.\"title\", (tag_pinned.\"entity_id\" IS NOT NULL) AS has_Pinned FROM \"doc\" AS t LEFT JOIN \"pinned\" AS tag_pinned ON tag_pinned.\"entity_id\" = t.\"id\" WHERE ? IS NOT NULL AND t.\"owner\" = ? ORDER BY t.\"id\" COLLATE BINARY ASC"
  labels := [.plain, .question ⟨4, .read, false⟩]
  join := none
  policyOf := [] }

def s5 : StmtEntry := {
  stmt := .update 4 [7] 0
  text := b!"UPDATE \"doc\" SET \"title\" = ? WHERE \"id\" = ?"
  labels := []
  join := none
  policyOf := [] }

def cert : Certificate := {
  names := names
  schema := schema
  ddl := ddl
  rules := rules
  stmts := [
  [s0, s1, s2, s3, s4, s5]]
  decisions := [
    ⟨.question ⟨4, .update, false⟩, .and .viewerPresent (.cmp (.subj 8) .eq .viewer), [100],
     List.flatten [
    [40, 40, 95, 95, 118, 105, 101, 119, 101, 114, 32, 33, 61, 61, 32, 110, 117, 108, 108, 41, 32, 38, 38, 32, 40, 105, 100, 79, 102, 40, 100, 46, 111, 119, 110, 101, 114, 41, 32, 61, 61, 61, 32, 105, 100, 79, 102, 40, 40, 95, 95, 118, 105, 101, 119, 101, 114, 32, 63, 32, 95, 95, 118, 105],
    [101, 119, 101, 114, 46, 105, 100, 32, 58, 32, 110, 117, 108, 108, 41, 41, 41, 41]]⟩]
  routes := [⟨[47, 100, 111, 99, 115], [0, 4], ⟨[], []⟩, 0, ⟨none, none⟩, []⟩, ⟨[47, 100, 111, 99, 115, 47, 58, 100], [0, 3], ⟨[], []⟩, 0, ⟨none, none⟩, []⟩]
  rowByRow := [] }

theorem certified : certify cert = true := by decide +kernel
theorem guarantees : Guarantees cert := certify_sound certified
