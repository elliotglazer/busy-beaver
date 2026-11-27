"""Export this chat's visible messages for the explicitly requested agent review."""
import hashlib
import json
from pathlib import Path

SOURCE = Path(r"C:\Users\glaze\.codex\sessions\2026\10\16\rollout-2026-10-16T22-12-21-01a14846-7b43-7992-86f1-860f7b735194.jsonl")
DEST = Path(__file__).parent / "astra62-briefing-20261119"
DEST.mkdir(exist_ok=True)
limit = SOURCE.stat().st_size
groups = {"conversation": [], "commentary": []}
omitted = {}
with SOURCE.open("rb") as stream:
    while stream.tell() < limit:
        line = stream.readline()
        if not line:
            break
        try:
            record = json.loads(line)
        except json.JSONDecodeError:
            continue
        payload = record.get("payload", {})
        if record.get("type") != "response_item" or payload.get("type") != "message":
            continue
        role = payload.get("role")
        if role not in ("user", "assistant"):
            continue
        blocks = payload.get("content", [])
        text = "\n".join(block.get("text", "") for block in blocks).strip()
        for block in blocks:
            if block.get("type") in ("image", "input_image", "local_image", "localImage"):
                metadata = {"type": block.get("type"), "path": block.get("path")}
                url = block.get("image_url", block.get("url"))
                if isinstance(url, dict):
                    url = url.get("url")
                if isinstance(url, str) and url.startswith("data:"):
                    metadata["inline_data_characters"] = len(url)
                    metadata["inline_data_sha256"] = hashlib.sha256(url.encode()).hexdigest()
                    metadata["note"] = "Binary image omitted from text; see this ordinal's original attachment or the local image path in the user message."
                elif url:
                    metadata["url"] = url
                text += "\n[Image attachment: " + json.dumps(metadata, ensure_ascii=False) + "]"
        if not text:
            continue
        if text.startswith(("<environment_context>", "<heartbeat>", "<external_codex_apps_open_page>", "# AGENTS.md instructions")):
            name = text.split("\n", 1)[0][:80]
            omitted[name] = omitted.get(name, 0) + 1
            continue
        if text.startswith('<codex_internal_context source="goal">'):
            omitted["automatic goal continuation"] = omitted.get("automatic goal continuation", 0) + 1
            continue
        if role == "assistant" and payload.get("channel") == "analysis":
            continue
        phase = payload.get("phase", payload.get("channel", "unspecified"))
        group = "conversation" if role == "user" or phase in ("final", "final_answer") else "commentary"
        groups[group].append({"ordinal": record.get("ordinal"), "timestamp": record.get("timestamp"), "role": role, "phase": phase, "text": text})

manifest = {"thread_id": "01a14846-7b43-7992-86f1-860f7b735194", "source_snapshot_bytes": limit, "omitted": omitted, "groups": {}}
for name, messages in groups.items():
    parts = []
    current = []
    size = 0
    def flush():
        if not current:
            return
        path = DEST / f"{name}-{len(parts)+1:03d}.txt"
        value = "".join(current)
        path.write_text(value, encoding="utf-8")
        parts.append({"file": path.name, "characters": len(value), "sha256": hashlib.sha256(value.encode()).hexdigest()})
    for message in messages:
        block = f"\n[ordinal {message['ordinal']} | {message['timestamp']} | {message['role']} | {message['phase']}]\n{message['text']}\n"
        if current and size + len(block) > 45000:
            flush()
            current = []
            size = 0
        current.append(block)
        size += len(block)
    flush()
    manifest["groups"][name] = {"messages": len(messages), "characters": sum(p["characters"] for p in parts), "parts": parts}
(DEST / "manifest.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8")
print(json.dumps({"directory": str(DEST), "groups": {k: {"messages": v["messages"], "characters": v["characters"], "parts": len(v["parts"])} for k, v in manifest["groups"].items()}}))
