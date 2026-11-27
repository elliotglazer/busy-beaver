import Lean
 def main : IO Unit := do
  let cmd := "test"
  IO.println s!"SELECTED_PATH {cmd}"
  let child ← IO.Process.spawn { cmd := cmd, args := #["--cacert", "test", "--location", "--connect-timeout", "10", "--max-time", "30", "--write-out", "%{json}", "--output", "test", "test"], stdin := .null, stdout := .piped, stderr := .piped }
  IO.println s!"CHILD_PID {child.pid}"
  let stdout ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
  let stderr ← child.stderr.readToEnd
  let code ← child.wait
  let stdout ← IO.ofExcept stdout.get
  IO.println s!"CURL_JSON {stdout}"
  IO.eprintln stderr
  IO.println s!"EXIT_CODE {code}"
  if code != 0 then throw <| IO.userError "curl process failed"
  let bytes ← IO.FS.readBinFile "test"
  IO.println s!"FILE_BYTES {bytes.size}"
  if bytes.size == 0 then throw <| IO.userError "empty cache blob"
